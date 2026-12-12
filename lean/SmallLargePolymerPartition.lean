/-!
# Module 1: Exact Finite-Lattice Small/Large-Field Partition of Unity & Connected-Polymer Representation

Standalone zero-Mathlib Lean 4.36.0 formalization of:
1. Ordered-field finite sum, product, and absolute-value foundations over any linearly ordered field `K`.
2. Exact small/large-field binomial product-to-subset expansion, Boolean partition of unity,
   orthogonality, idempotence, and observable sector decomposition on `Fin n`.
3. Exact connected-component factorization for block-multiplicative weights and symmetric
   edge-local pair interactions on arbitrary finite graphs (zero cross-component leakage).
4. Exact hard-core polymer-gas Gruber-Kunz / Mayer 1-polymer recursion, alternating
   spanning-subgraph inclusion-exclusion expansion, Bonferroni 1st- and 2nd-order envelopes,
   Balaban-Dimock R-operation normalization invariance, and non-empty large-field upper bounds.
-/

namespace BalabanDimockStructure

set_option linter.unusedSectionVars false

section OrderedFieldFoundations

variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]

theorem le_refl_K (a : K) : a ≤ a := by grind

theorem if_pos_K {c : Prop} {inst : Decidable c} {a b : K} (h : c) :
    (@ite K c inst a b) = a := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

theorem if_neg_K {c : Prop} {inst : Decidable c} {a b : K} (h : ¬c) :
    (@ite K c inst a b) = b := by
  cases inst with
  | isTrue ht => exact absurd ht h
  | isFalse _ => rfl

theorem mul_nonneg_of {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  by_cases ha0 : a = 0
  · subst ha0; grind
  · by_cases hb0 : b = 0
    · subst hb0; grind
    · have ha' : 0 < a := by grind
      have hb' : 0 < b := by grind
      have h : 0 * b < a * b := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right ha' hb'
      grind

theorem mul_pos_of {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have h : 0 * b < a * b := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right ha hb
  grind

theorem mul_le_mul_of_nonneg_left {a b c : K} (hab : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have h : 0 ≤ c * (b - a) := mul_nonneg_of hc (by grind)
  grind

theorem mul_le_mul_of_nonneg_right {a b c : K} (hab : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  have h : 0 ≤ (b - a) * c := mul_nonneg_of (by grind) hc
  grind

theorem sq_nonneg (a : K) : 0 ≤ a * a := by
  rcases Std.IsLinearOrder.le_total 0 a with h | h
  · exact mul_nonneg_of h h
  · have h' : 0 ≤ -a := by grind
    have hmul : 0 ≤ (-a) * (-a) := mul_nonneg_of h' h'
    grind

theorem inv_pos_of {a : K} (ha : 0 < a) : 0 < a⁻¹ := by
  have htot : 0 < a⁻¹ ∨ a⁻¹ ≤ 0 := by
    rcases Std.IsLinearOrder.le_total a⁻¹ 0 with h | h
    · exact Or.inr h
    · by_cases h0 : a⁻¹ = 0
      · exact Or.inr (by grind)
      · exact Or.inl (by grind)
  rcases htot with h | h
  · exact h
  · have hmul : a * a⁻¹ ≤ a * 0 := mul_le_mul_of_nonneg_left h (by grind)
    have hone : a * a⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel (by grind)
    have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
    grind

theorem inv_nonneg_of {a : K} (ha : 0 ≤ a) : 0 ≤ a⁻¹ := by
  by_cases ha0 : a = 0
  · subst ha0
    have h0 : (0 : K)⁻¹ = 0 := Lean.Grind.Field.inv_zero
    grind
  · have hpos : 0 < a⁻¹ := inv_pos_of (by grind)
    grind

theorem inv_le_inv_of_pos {a b : K} (ha : 0 < a) (hab : a ≤ b) : b⁻¹ ≤ a⁻¹ := by
  have hb : 0 < b := by grind
  have hai : 0 < a⁻¹ := inv_pos_of ha
  have hbi : 0 < b⁻¹ := inv_pos_of hb
  have h1 : a * a⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel (by grind)
  have h2 : b * b⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel (by grind)
  have h3 : a * b⁻¹ ≤ b * b⁻¹ := mul_le_mul_of_nonneg_right hab (by grind)
  have h4 : a⁻¹ * (a * b⁻¹) ≤ a⁻¹ * (b * b⁻¹) := mul_le_mul_of_nonneg_left h3 (by grind)
  grind

def absK [DecidableLE K] (a : K) : K :=
  if 0 ≤ a then a else -a

theorem absK_nonneg [DecidableLE K] (a : K) : 0 ≤ absK a := by
  unfold absK
  split
  · assumption
  · rename_i h
    rcases Std.IsLinearOrder.le_total 0 a with h1 | h2
    · exact absurd h1 h
    · grind

theorem le_absK [DecidableLE K] (a : K) : a ≤ absK a := by
  unfold absK
  split
  · exact le_refl_K a
  · rename_i h
    rcases Std.IsLinearOrder.le_total 0 a with h1 | h2
    · exact absurd h1 h
    · grind

theorem neg_le_absK [DecidableLE K] (a : K) : -a ≤ absK a := by
  unfold absK
  split
  · grind
  · exact le_refl_K (-a)

theorem absK_neg [DecidableLE K] (a : K) : absK (-a) = absK a := by
  unfold absK
  split <;> split
  · grind
  · rfl
  · grind
  · rename_i h1 h2
    rcases Std.IsLinearOrder.le_total 0 a with ha | ha
    · exact absurd ha h2
    · exact absurd (by grind : 0 ≤ -a) h1

theorem absK_le_iff [DecidableLE K] {a b : K} : absK a ≤ b ↔ (-b ≤ a ∧ a ≤ b) := by
  constructor
  · intro h
    have h1 := le_absK a
    have h2 := neg_le_absK a
    grind
  · intro ⟨h1, h2⟩
    unfold absK
    split <;> grind

theorem absK_add_le [DecidableLE K] (a b : K) : absK (a + b) ≤ absK a + absK b := by
  rw [absK_le_iff]
  have ha1 := le_absK a
  have ha2 := neg_le_absK a
  have hb1 := le_absK b
  have hb2 := neg_le_absK b
  grind

theorem absK_of_nonneg [DecidableLE K] {a : K} (ha : 0 ≤ a) : absK a = a := by
  unfold absK
  rw [if_pos_K ha]

theorem absK_mul [DecidableLE K] (a b : K) : absK (a * b) = absK a * absK b := by
  rcases Std.IsLinearOrder.le_total 0 a with ha | ha <;>
  rcases Std.IsLinearOrder.le_total 0 b with hb | hb
  · rw [absK_of_nonneg ha, absK_of_nonneg hb, absK_of_nonneg (mul_nonneg_of ha hb)]
  · have hnb : 0 ≤ -b := by grind
    have hmul : 0 ≤ a * (-b) := mul_nonneg_of ha hnb
    rw [absK_of_nonneg ha, ← absK_neg b, absK_of_nonneg hnb, ← absK_neg (a * b)]
    have heq : -(a * b) = a * (-b) := by grind
    rw [heq, absK_of_nonneg hmul]
  · have hna : 0 ≤ -a := by grind
    have hmul : 0 ≤ (-a) * b := mul_nonneg_of hna hb
    rw [← absK_neg a, absK_of_nonneg hna, absK_of_nonneg hb, ← absK_neg (a * b)]
    have heq : -(a * b) = (-a) * b := by grind
    rw [heq, absK_of_nonneg hmul]
  · have hna : 0 ≤ -a := by grind
    have hnb : 0 ≤ -b := by grind
    have hmul : 0 ≤ (-a) * (-b) := mul_nonneg_of hna hnb
    have heq : a * b = (-a) * (-b) := by grind
    rw [← absK_neg a, ← absK_neg b, absK_of_nonneg hna, absK_of_nonneg hnb, heq, absK_of_nonneg hmul]

def fsum : (n : Nat) → (Fin n → K) → K
  | 0, _ => 0
  | n + 1, f => fsum n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

def fprod : (n : Nat) → (Fin n → K) → K
  | 0, _ => 1
  | n + 1, f => fprod n (fun i => f i.castSucc) * f ⟨n, Nat.lt_succ_self n⟩

theorem fsum_zero_eq (f : Fin 0 → K) : fsum 0 f = 0 := rfl
theorem fsum_succ_eq (n : Nat) (f : Fin (n + 1) → K) :
    fsum (n + 1) f = fsum n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩ := rfl

theorem fprod_zero_eq (f : Fin 0 → K) : fprod 0 f = 1 := rfl
theorem fprod_succ_eq (n : Nat) (f : Fin (n + 1) → K) :
    fprod (n + 1) f = fprod n (fun i => f i.castSucc) * f ⟨n, Nat.lt_succ_self n⟩ := rfl

theorem fsum_zero (n : Nat) : fsum n (fun _ => (0 : K)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fsum_succ_eq, ih]; grind

theorem fsum_add (n : Nat) (f g : Fin n → K) :
    fsum n (fun i => f i + g i) = fsum n f + fsum n g := by
  induction n with
  | zero => rw [fsum_zero_eq, fsum_zero_eq, fsum_zero_eq]; grind
  | succ n ih => rw [fsum_succ_eq, fsum_succ_eq, fsum_succ_eq, ih]; grind

theorem fsum_sub (n : Nat) (f g : Fin n → K) :
    fsum n (fun i => f i - g i) = fsum n f - fsum n g := by
  induction n with
  | zero => rw [fsum_zero_eq, fsum_zero_eq, fsum_zero_eq]; grind
  | succ n ih => rw [fsum_succ_eq, fsum_succ_eq, fsum_succ_eq, ih]; grind

theorem fsum_neg (n : Nat) (f : Fin n → K) :
    fsum n (fun i => -f i) = -fsum n f := by
  induction n with
  | zero => rw [fsum_zero_eq, fsum_zero_eq]; grind
  | succ n ih => rw [fsum_succ_eq, fsum_succ_eq, ih]; grind

theorem fsum_mul_left (n : Nat) (c : K) (f : Fin n → K) :
    fsum n (fun i => c * f i) = c * fsum n f := by
  induction n with
  | zero => rw [fsum_zero_eq, fsum_zero_eq]; grind
  | succ n ih => rw [fsum_succ_eq, fsum_succ_eq, ih]; grind

theorem fsum_mul_right (n : Nat) (f : Fin n → K) (c : K) :
    fsum n (fun i => f i * c) = fsum n f * c := by
  induction n with
  | zero => rw [fsum_zero_eq, fsum_zero_eq]; grind
  | succ n ih => rw [fsum_succ_eq, fsum_succ_eq, ih]; grind

theorem fsum_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) :
    fsum n f = fsum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fsum_succ_eq, fsum_succ_eq, ih (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

theorem fsum_le_fsum {n : Nat} {f g : Fin n → K} (h : ∀ i, f i ≤ g i) :
    fsum n f ≤ fsum n g := by
  induction n with
  | zero => rw [fsum_zero_eq, fsum_zero_eq]; exact le_refl_K 0
  | succ n ih =>
    rw [fsum_succ_eq, fsum_succ_eq]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h ⟨n, Nat.lt_succ_self n⟩
    grind

theorem fsum_nonneg {n : Nat} {f : Fin n → K} (h : ∀ i, 0 ≤ f i) :
    0 ≤ fsum n f := by
  have hle := fsum_le_fsum h
  rw [fsum_zero] at hle
  exact hle

theorem absK_fsum_le [DecidableLE K] (n : Nat) (f : Fin n → K) :
    absK (fsum n f) ≤ fsum n (fun i => absK (f i)) := by
  induction n with
  | zero => rw [fsum_zero_eq, fsum_zero_eq, absK_of_nonneg (le_refl_K 0)]; exact le_refl_K 0
  | succ n ih =>
    rw [fsum_succ_eq, fsum_succ_eq]
    have h1 := absK_add_le (fsum n (fun i => f i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩)
    have h2 := ih (fun i => f i.castSucc)
    grind

theorem fsum_swap (m n : Nat) (f : Fin m → Fin n → K) :
    fsum m (fun i => fsum n (fun j => f i j)) = fsum n (fun j => fsum m (fun i => f i j)) := by
  induction m with
  | zero =>
    rw [fsum_zero_eq]
    have hz : (fun j : Fin n => fsum 0 (fun i => f i j)) = (fun _ => (0 : K)) := rfl
    rw [hz, fsum_zero]
  | succ m ih =>
    rw [fsum_succ_eq, ih (fun i j => f i.castSucc j)]
    have hpt : ∀ j : Fin n,
        fsum (m + 1) (fun i => f i j) =
        fsum m (fun i => f i.castSucc j) + f ⟨m, Nat.lt_succ_self m⟩ j := fun _ => rfl
    rw [fsum_congr hpt, fsum_add]

theorem fsum_cauchy_schwarz (n : Nat) (a b : Fin n → K) :
    (fsum n (fun i => a i * b i)) * (fsum n (fun i => a i * b i)) ≤
      (fsum n (fun i => a i * a i)) * (fsum n (fun i => b i * b i)) := by
  have hnonneg :
      0 ≤ fsum n (fun i => fsum n (fun j => (a i * b j - a j * b i) * (a i * b j - a j * b i))) :=
    fsum_nonneg (fun i => fsum_nonneg (fun j => sq_nonneg _))
  have hexp :
      fsum n (fun i => fsum n (fun j => (a i * b j - a j * b i) * (a i * b j - a j * b i))) =
      (2 : K) * ((fsum n (fun i => a i * a i)) * (fsum n (fun j => b j * b j)) -
        (fsum n (fun i => a i * b i)) * (fsum n (fun j => a j * b j))) := by
    have hinner : ∀ i : Fin n,
        fsum n (fun j => (a i * b j - a j * b i) * (a i * b j - a j * b i)) =
        (a i * a i) * fsum n (fun j => b j * b j) -
        (2 : K) * (a i * b i) * fsum n (fun j => a j * b j) +
        (b i * b i) * fsum n (fun j => a j * a j) := by
      intro i
      have hpoint : ∀ j : Fin n,
          (a i * b j - a j * b i) * (a i * b j - a j * b i) =
          (a i * a i) * (b j * b j) + (-(2 : K) * (a i * b i)) * (a j * b j) +
          (b i * b i) * (a j * a j) := by intro j; grind
      rw [fsum_congr hpoint, fsum_add, fsum_add, fsum_mul_left, fsum_mul_left, fsum_mul_left]
      grind
    rw [fsum_congr hinner]
    have hsplit : ∀ i : Fin n,
        (a i * a i) * fsum n (fun j => b j * b j) -
        (2 : K) * (a i * b i) * fsum n (fun j => a j * b j) +
        (b i * b i) * fsum n (fun j => a j * a j) =
        ((a i * a i) * fsum n (fun j => b j * b j) +
        (-(2 : K) * fsum n (fun j => a j * b j)) * (a i * b i)) +
        (b i * b i) * fsum n (fun j => a j * a j) := by intro i; grind
    rw [fsum_congr hsplit, fsum_add, fsum_add, fsum_mul_right, fsum_mul_left, fsum_mul_right]
    grind
  rw [hexp] at hnonneg
  have h2pos : (0 : K) < 2 := by
    have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
    grind
  have hinv := inv_pos_of h2pos
  have hmul := mul_le_mul_of_nonneg_left hnonneg (by grind : (0 : K) ≤ (2 : K)⁻¹)
  have h2inv : (2 : K)⁻¹ * (2 : K) = 1 := Lean.Grind.Field.inv_mul_cancel (by grind)
  grind

theorem fprod_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) :
    fprod n f = fprod n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fprod_succ_eq, fprod_succ_eq, ih (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

theorem fprod_one (n : Nat) : fprod n (fun _ => (1 : K)) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fprod_succ_eq, ih]; grind

theorem fprod_mul (n : Nat) (f g : Fin n → K) :
    fprod n (fun i => f i * g i) = fprod n f * fprod n g := by
  induction n with
  | zero => rw [fprod_zero_eq, fprod_zero_eq, fprod_zero_eq]; grind
  | succ n ih => rw [fprod_succ_eq, fprod_succ_eq, fprod_succ_eq, ih]; grind

theorem fprod_nonneg {n : Nat} {f : Fin n → K} (h : ∀ i, 0 ≤ f i) :
    0 ≤ fprod n f := by
  induction n with
  | zero =>
    rw [fprod_zero_eq]
    have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
    grind
  | succ n ih =>
    rw [fprod_succ_eq]
    exact mul_nonneg_of (ih (fun i => h i.castSucc)) (h ⟨n, Nat.lt_succ_self n⟩)

theorem fprod_le_fprod {n : Nat} {f g : Fin n → K}
    (hf : ∀ i, 0 ≤ f i) (hfg : ∀ i, f i ≤ g i) :
    fprod n f ≤ fprod n g := by
  induction n with
  | zero => rw [fprod_zero_eq, fprod_zero_eq]; exact le_refl_K 1
  | succ n ih =>
    rw [fprod_succ_eq, fprod_succ_eq]
    have h1 := ih (fun i => hf i.castSucc) (fun i => hfg i.castSucc)
    have h2 := hfg ⟨n, Nat.lt_succ_self n⟩
    have hp1 : 0 ≤ fprod n (fun i => f i.castSucc) := fprod_nonneg (fun i => hf i.castSucc)
    have hg_last : 0 ≤ g ⟨n, Nat.lt_succ_self n⟩ := by
      have hf_last := hf ⟨n, Nat.lt_succ_self n⟩
      grind
    have s1' := mul_le_mul_of_nonneg_right h1 hg_last
    have s2' := mul_le_mul_of_nonneg_left h2 hp1
    grind

theorem fprod_eq_zero_of_exists {n : Nat} {f : Fin n → K} (i₀ : Fin n) (h0 : f i₀ = 0) :
    fprod n f = 0 := by
  induction n with
  | zero => exact nomatch i₀
  | succ n ih =>
    rw [fprod_succ_eq]
    by_cases hlast : i₀.val = n
    · have heq : i₀ = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hlast
      rw [← heq, h0]; grind
    · have hlt : i₀.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i₀.isLt) hlast
      have hcast : (⟨i₀.val, hlt⟩ : Fin n).castSucc = i₀ := Fin.ext rfl
      have h0' : (fun i : Fin n => f i.castSucc) ⟨i₀.val, hlt⟩ = 0 := by
        simpa [hcast] using h0
      have hz := ih (f := fun i : Fin n => f i.castSucc) ⟨i₀.val, hlt⟩ h0'
      rw [hz]; grind

theorem fprod_swap (m n : Nat) (f : Fin m → Fin n → K) :
    fprod m (fun i => fprod n (fun j => f i j)) = fprod n (fun j => fprod m (fun i => f i j)) := by
  induction m with
  | zero =>
    rw [fprod_zero_eq]
    have ho : (fun j : Fin n => fprod 0 (fun i => f i j)) = (fun _ => (1 : K)) := rfl
    rw [ho, fprod_one]
  | succ m ih =>
    rw [fprod_succ_eq, ih (fun i j => f i.castSucc j)]
    have hpt : ∀ j : Fin n,
        fprod (m + 1) (fun i => f i j) =
        fprod m (fun i => f i.castSucc j) * f ⟨m, Nat.lt_succ_self m⟩ j := fun _ => rfl
    rw [fprod_congr hpt, fprod_mul]

end OrderedFieldFoundations

/-! ## Section 2: Subset Sums and Exact Small/Large-Field Partition of Unity -/

section SmallLargePartition

variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]

/-- Append a boolean choice for the last block `n` to a subset `S` of `Fin n`. -/
def snocBool {n : Nat} (S : Fin n → Bool) (b : Bool) : Fin (n + 1) → Bool :=
  fun i => if h : i.val < n then S ⟨i.val, h⟩ else b

theorem snocBool_castSucc {n : Nat} (S : Fin n → Bool) (b : Bool) (i : Fin n) :
    snocBool S b i.castSucc = S i := by
  unfold snocBool
  simp [i.isLt]

theorem snocBool_last {n : Nat} (S : Fin n → Bool) (b : Bool) :
    snocBool S b ⟨n, Nat.lt_succ_self n⟩ = b := by
  unfold snocBool
  simp

/-- Exact sum over all `2^n` subsets `Ω : Fin n → Bool`. -/
def subsetSum : (n : Nat) → ((Fin n → Bool) → K) → K
  | 0, F => F (fun i => nomatch i)
  | n + 1, F =>
      subsetSum n (fun S => F (snocBool S false)) +
      subsetSum n (fun S => F (snocBool S true))

theorem subsetSum_zero_eq (F : (Fin 0 → Bool) → K) :
    subsetSum 0 F = F (fun i => nomatch i) := rfl

theorem subsetSum_succ_eq (n : Nat) (F : (Fin (n + 1) → Bool) → K) :
    subsetSum (n + 1) F =
      subsetSum n (fun S => F (snocBool S false)) +
      subsetSum n (fun S => F (snocBool S true)) := rfl

theorem subsetSum_congr {n : Nat} {F G : (Fin n → Bool) → K} (h : ∀ S, F S = G S) :
    subsetSum n F = subsetSum n G := by
  induction n with
  | zero => rw [subsetSum_zero_eq, subsetSum_zero_eq]; exact h _
  | succ n ih =>
    rw [subsetSum_succ_eq, subsetSum_succ_eq,
        ih (fun S => h (snocBool S false)), ih (fun S => h (snocBool S true))]

theorem subsetSum_add (n : Nat) (F G : (Fin n → Bool) → K) :
    subsetSum n (fun S => F S + G S) = subsetSum n F + subsetSum n G := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [subsetSum_succ_eq, subsetSum_succ_eq, subsetSum_succ_eq,
        ih (fun S => F (snocBool S false)) (fun S => G (snocBool S false)),
        ih (fun S => F (snocBool S true)) (fun S => G (snocBool S true))]
    grind

theorem subsetSum_mul_left (n : Nat) (c : K) (F : (Fin n → Bool) → K) :
    subsetSum n (fun S => c * F S) = c * subsetSum n F := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [subsetSum_succ_eq, subsetSum_succ_eq,
        ih (fun S => F (snocBool S false)), ih (fun S => F (snocBool S true))]
    grind

theorem subsetSum_zero (n : Nat) : subsetSum n (fun _ => (0 : K)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [subsetSum_succ_eq, ih]; grind

theorem subsetSum_le {n : Nat} {F G : (Fin n → Bool) → K} (h : ∀ S, F S ≤ G S) :
    subsetSum n F ≤ subsetSum n G := by
  induction n with
  | zero => rw [subsetSum_zero_eq, subsetSum_zero_eq]; exact h _
  | succ n ih =>
    rw [subsetSum_succ_eq, subsetSum_succ_eq]
    have h1 := ih (fun S => h (snocBool S false))
    have h2 := ih (fun S => h (snocBool S true))
    grind

theorem subsetSum_nonneg {n : Nat} {F : (Fin n → Bool) → K} (h : ∀ S, 0 ≤ F S) :
    0 ≤ subsetSum n F := by
  have hle := subsetSum_le h
  rw [subsetSum_zero] at hle
  exact hle

theorem absK_subsetSum_le [DecidableLE K] (n : Nat) (F : (Fin n → Bool) → K) :
    absK (subsetSum n F) ≤ subsetSum n (fun S => absK (F S)) := by
  induction n with
  | zero => rw [subsetSum_zero_eq, subsetSum_zero_eq]; exact le_refl_K _
  | succ n ih =>
    rw [subsetSum_succ_eq, subsetSum_succ_eq]
    have htri := absK_add_le
      (subsetSum n (fun S => F (snocBool S false)))
      (subsetSum n (fun S => F (snocBool S true)))
    have h1 := ih (fun S => F (snocBool S false))
    have h2 := ih (fun S => F (snocBool S true))
    grind

/-- Small/large-field sector weight `χ_Ω^ℓ χ_{Ω^c}^s = ∏_{i ∈ Ω} l_i · ∏_{i ∉ Ω} s_i`. -/
def sectorWeight (n : Nat) (s l : Fin n → K) (Ω : Fin n → Bool) : K :=
  fprod n (fun i => if Ω i then l i else s i)

/-- **Theorem 1.1 (Exact Small/Large-Field Product-to-Subset Expansion):**
For arbitrary block weights `s, l : Fin n → K`,
`∏_{b} (s_b + l_b) = ∑_{Ω ⊆ B} (∏_{b ∈ Ω} l_b)(∏_{b ∉ Ω} s_b)`. -/
theorem small_large_partition_of_unity_expansion (n : Nat) (s l : Fin n → K) :
    fprod n (fun i => s i + l i) = subsetSum n (sectorWeight n s l) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fprod_succ_eq, subsetSum_succ_eq]
    have hf : subsetSum n (fun S => sectorWeight (n + 1) s l (snocBool S false)) =
        subsetSum n (sectorWeight n (fun i => s i.castSucc) (fun i => l i.castSucc)) *
        s ⟨n, Nat.lt_succ_self n⟩ := by
      have hpt : ∀ S : Fin n → Bool,
          sectorWeight (n + 1) s l (snocBool S false) =
          s ⟨n, Nat.lt_succ_self n⟩ *
          sectorWeight n (fun i => s i.castSucc) (fun i => l i.castSucc) S := by
        intro S
        unfold sectorWeight
        rw [fprod_succ_eq, snocBool_last]
        have hc : fprod n (fun i => if snocBool S false i.castSucc then l i.castSucc else s i.castSucc) =
            fprod n (fun i => if S i then l i.castSucc else s i.castSucc) :=
          fprod_congr (fun i => by rw [snocBool_castSucc])
        rw [hc]
        simp
        grind
      rw [subsetSum_congr hpt, subsetSum_mul_left]
      grind
    have ht : subsetSum n (fun S => sectorWeight (n + 1) s l (snocBool S true)) =
        subsetSum n (sectorWeight n (fun i => s i.castSucc) (fun i => l i.castSucc)) *
        l ⟨n, Nat.lt_succ_self n⟩ := by
      have hpt : ∀ S : Fin n → Bool,
          sectorWeight (n + 1) s l (snocBool S true) =
          l ⟨n, Nat.lt_succ_self n⟩ *
          sectorWeight n (fun i => s i.castSucc) (fun i => l i.castSucc) S := by
        intro S
        unfold sectorWeight
        rw [fprod_succ_eq, snocBool_last]
        have hc : fprod n (fun i => if snocBool S true i.castSucc then l i.castSucc else s i.castSucc) =
            fprod n (fun i => if S i then l i.castSucc else s i.castSucc) :=
          fprod_congr (fun i => by rw [snocBool_castSucc])
        rw [hc]
        simp
        grind
      rw [subsetSum_congr hpt, subsetSum_mul_left]
      grind
    rw [hf, ht, ih (fun i => s i.castSucc) (fun i => l i.castSucc)]
    grind

/-- **Theorem 1.2 (Exact Boolean Partition of Unity):**
When `s_b + l_b = 1` for every block `b ∈ Fin n`, `∑_{Ω} χ_Ω^ℓ χ_{Ω^c}^s = 1`. -/
theorem boolean_partition_of_unity {n : Nat} {s l : Fin n → K}
    (hpart : ∀ i, s i + l i = 1) :
    subsetSum n (sectorWeight n s l) = 1 := by
  rw [← small_large_partition_of_unity_expansion]
  rw [fprod_congr hpart, fprod_one]

/-- **Theorem 1.3 (Exact Sector Orthogonality):**
When `s_b * l_b = 0` for every block `b`, distinct large-field regions `Ω₁ ≠ Ω₂`
have identically orthogonal sector indicators: `χ_{Ω₁} · χ_{Ω₂} = 0`. -/
theorem sector_orthogonality {n : Nat} {s l : Fin n → K}
    (hdisj : ∀ i, s i * l i = 0) {Ω₁ Ω₂ : Fin n → Bool} (hne : ∃ i, Ω₁ i ≠ Ω₂ i) :
    sectorWeight n s l Ω₁ * sectorWeight n s l Ω₂ = 0 := by
  unfold sectorWeight
  rw [← fprod_mul]
  rcases hne with ⟨i₀, hi₀⟩
  apply fprod_eq_zero_of_exists i₀
  cases h1 : Ω₁ i₀ <;> cases h2 : Ω₂ i₀
  · rw [h1, h2] at hi₀; exact absurd rfl hi₀
  · simp; exact hdisj i₀
  · simp; have := hdisj i₀; grind
  · rw [h1, h2] at hi₀; exact absurd rfl hi₀

/-- **Theorem 1.4 (Exact Sector Idempotence):**
When `s_b` and `l_b` are idempotent indicators, each sector weight `χ_Ω^ℓ χ_{Ω^c}^s`
is itself idempotent. -/
theorem sector_idempotence {n : Nat} {s l : Fin n → K}
    (hs : ∀ i, s i * s i = s i) (hl : ∀ i, l i * l i = l i) (Ω : Fin n → Bool) :
    sectorWeight n s l Ω * sectorWeight n s l Ω = sectorWeight n s l Ω := by
  unfold sectorWeight
  rw [← fprod_mul]
  apply fprod_congr
  intro i
  cases Ω i <;> simp [hs i, hl i]

/-- **Theorem 1.5 (Finite-Measure Sector Decomposition Identity):**
For any finite configuration space `Fin m` with weights `μ : Fin m → K` and block
partitions `s, l : Fin m → Fin n → K` satisfying `s x b + l x b = 1`, the total
partition function decomposes identically across large-field regions `Ω`. -/
theorem finite_measure_sector_decomposition (m n : Nat) (μ : Fin m → K)
    (s l : Fin m → Fin n → K) (hpart : ∀ x i, s x i + l x i = 1) :
    fsum m μ = subsetSum n (fun Ω => fsum m (fun x => μ x * sectorWeight n (s x) (l x) Ω)) := by
  induction m with
  | zero =>
    rw [fsum_zero_eq]
    have hz : (fun Ω : Fin n → Bool => fsum 0 (fun x => μ x * sectorWeight n (s x) (l x) Ω)) =
        (fun _ => (0 : K)) := rfl
    rw [hz, subsetSum_zero]
  | succ m ih =>
    rw [fsum_succ_eq]
    have hsplit :
        (fun Ω : Fin n → Bool => fsum (m + 1) (fun x => μ x * sectorWeight n (s x) (l x) Ω)) =
        (fun Ω => fsum m (fun x => μ x.castSucc * sectorWeight n (s x.castSucc) (l x.castSucc) Ω) +
          μ ⟨m, Nat.lt_succ_self m⟩ *
            sectorWeight n (s ⟨m, Nat.lt_succ_self m⟩) (l ⟨m, Nat.lt_succ_self m⟩) Ω) := rfl
    rw [hsplit, subsetSum_add]
    have hlast :
        subsetSum n (fun Ω => μ ⟨m, Nat.lt_succ_self m⟩ *
          sectorWeight n (s ⟨m, Nat.lt_succ_self m⟩) (l ⟨m, Nat.lt_succ_self m⟩) Ω) =
        μ ⟨m, Nat.lt_succ_self m⟩ := by
      rw [subsetSum_mul_left, boolean_partition_of_unity (hpart ⟨m, Nat.lt_succ_self m⟩)]
      grind
    rw [hlast, ← ih (fun x => μ x.castSucc) (fun x => s x.castSucc) (fun x => l x.castSucc)
          (fun x i => hpart x.castSucc i)]

end SmallLargePartition

/-! ## Section 3: Exact Connected-Component Factorization into Polymers -/

section ConnectedComponentFactorization

variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]

/-- Subset-restricted product `W(S) = ∏_{i ∈ S} w_i`. -/
def subsetProd (n : Nat) (w : Fin n → K) (S : Fin n → Bool) : K :=
  fprod n (fun i => if S i then w i else 1)

/-- Pair-interaction weight `Ψ(S) = ∏_{i, j ∈ S} ψ(i, j)`. -/
def pairInteractionWeight (n : Nat) (ψ : Fin n → Fin n → K) (S : Fin n → Bool) : K :=
  fprod n (fun i => fprod n (fun j => if S i && S j then ψ i j else 1))

/-- A disjoint cover of `Ω : Fin n → Bool` by `k` components `C : Fin k → (Fin n → Bool)`. -/
structure DisjointCover (n k : Nat) (Ω : Fin n → Bool) (C : Fin k → (Fin n → Bool)) : Prop where
  sub : ∀ r i, C r i = true → Ω i = true
  cover : ∀ i, Ω i = true → ∃ r, C r i = true
  disj : ∀ r₁ r₂ i, C r₁ i = true → C r₂ i = true → r₁ = r₂

/-- A connected-component decomposition of `Ω` relative to adjacency `adj`:
disjoint cover with ZERO cross-component edges. -/
structure ComponentDecomp (n k : Nat) (adj : Fin n → Fin n → Bool)
    (Ω : Fin n → Bool) (C : Fin k → (Fin n → Bool)) : Prop extends DisjointCover n k Ω C where
  no_cross_edge : ∀ r₁ r₂ i j, r₁ ≠ r₂ → C r₁ i = true → C r₂ j = true → adj i j = false

private theorem fprod_one_except {k : Nat} (r₀ : Fin k) (v : K)
    (f : Fin k → K) (hf_eq : f r₀ = v) (hf_other : ∀ r, r ≠ r₀ → f r = 1) :
    fprod k f = v := by
  induction k with
  | zero => exact nomatch r₀
  | succ k ih =>
    rw [fprod_succ_eq]
    by_cases hlast : r₀.val = k
    · have heq : r₀ = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hlast
      have hprefix : fprod k (fun r => f r.castSucc) = 1 := by
        rw [fprod_congr (fun r => hf_other r.castSucc (by
          intro hcon
          have hv : r.val = k := by rw [heq] at hcon; exact congrArg Fin.val hcon
          exact Nat.ne_of_lt r.isLt hv))]
        exact fprod_one k
      rw [hprefix, ← heq, hf_eq]; grind
    · have hlt : r₀.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp r₀.isLt) hlast
      have hcast : (⟨r₀.val, hlt⟩ : Fin k).castSucc = r₀ := Fin.ext rfl
      have hlast_one : f ⟨k, Nat.lt_succ_self k⟩ = 1 :=
        hf_other ⟨k, Nat.lt_succ_self k⟩ (fun hcon => hlast (congrArg Fin.val hcon).symm)
      have hpref := ih ⟨r₀.val, hlt⟩ (fun r => f r.castSucc) (by simpa [hcast] using hf_eq)
        (fun r hne => hf_other r.castSucc (fun hcon => hne (Fin.ext (by
          have := congrArg Fin.val hcon; exact this))))
      rw [hpref, hlast_one]; grind

/-- **Theorem 1.6 (Exact Connected-Component Factorization of Block-Multiplicative Weights):**
For any disjoint component decomposition `Ω = ⊔_{r=0}^{k-1} C_r`,
`W(Ω) = ∏_{r=0}^{k-1} W(C_r)` identically. -/
theorem connected_component_weight_factorization {n k : Nat} (w : Fin n → K)
    {Ω : Fin n → Bool} {C : Fin k → (Fin n → Bool)} (hcov : DisjointCover n k Ω C) :
    subsetProd n w Ω = fprod k (fun r => subsetProd n w (C r)) := by
  unfold subsetProd
  rw [fprod_swap]
  apply fprod_congr
  intro i
  cases hΩ : Ω i
  · simp
    have hall : ∀ r : Fin k, (if C r i then w i else 1) = 1 := by
      intro r
      cases hC : C r i
      · rfl
      · have := hcov.sub r i hC
        rw [hΩ] at this; cases this
    rw [fprod_congr hall, fprod_one]
  · simp
    rcases hcov.cover i hΩ with ⟨r₀, hr₀⟩
    symm
    apply fprod_one_except r₀ (w i)
    · simp [hr₀]
    · intro r hne
      cases hC : C r i
      · rfl
      · exact absurd (hcov.disj r r₀ i hC hr₀) hne

/-- **Theorem 1.7 (Exact Connected-Component Factorization of Edge-Local Pair Interactions):**
If `ψ(i, j) = 1` whenever `adj i j = false` and `C` is a connected-component decomposition
of `Ω` (zero cross-edges between distinct components), then the full pair-interaction weight
factorizes identically over connected components with ZERO cross-component terms:
`Ψ(Ω) = ∏_{r=0}^{k-1} Ψ(C_r)`. -/
theorem edge_local_interaction_component_factorization {n k : Nat}
    (adj : Fin n → Fin n → Bool) (ψ : Fin n → Fin n → K)
    (hlocal : ∀ i j, adj i j = false → ψ i j = 1)
    {Ω : Fin n → Bool} {C : Fin k → (Fin n → Bool)}
    (hdec : ComponentDecomp n k adj Ω C) :
    pairInteractionWeight n ψ Ω = fprod k (fun r => pairInteractionWeight n ψ (C r)) := by
  unfold pairInteractionWeight
  rw [fprod_swap k n]
  apply fprod_congr
  intro i
  rw [fprod_swap k n]
  apply fprod_congr
  intro j
  cases hΩi : Ω i <;> cases hΩj : Ω j
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    symm; refine Eq.trans (fprod_congr fun r => ?_) (fprod_one k)
    cases hCi : C r i
    · simp
    · have := hdec.sub r i hCi; rw [hΩi] at this; cases this
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    symm; refine Eq.trans (fprod_congr fun r => ?_) (fprod_one k)
    cases hCi : C r i
    · simp
    · have := hdec.sub r i hCi; rw [hΩi] at this; cases this
  · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    symm; refine Eq.trans (fprod_congr fun r => ?_) (fprod_one k)
    cases hCj : C r j
    · simp
    · have := hdec.sub r j hCj; rw [hΩj] at this; cases this
  · simp only [Bool.and_self, ↓reduceIte]
    rcases hdec.cover i hΩi with ⟨ri, hri⟩
    rcases hdec.cover j hΩj with ⟨rj, hrj⟩
    by_cases hsame : ri = rj
    · subst hsame
      symm
      apply fprod_one_except ri (ψ i j)
      · simp [hri, hrj]
      · intro r hne
        cases hCi : C r i
        · simp
        · exact absurd (hdec.disj r ri i hCi hri) hne
    · have hadj : adj i j = false := hdec.no_cross_edge ri rj i j hsame hri hrj
      rw [hlocal i j hadj]
      symm; refine Eq.trans (fprod_congr fun r => ?_) (fprod_one k)
      cases hCi : C r i
      · simp
      · cases hCj : C r j
        · simp
        · have h1 := hdec.disj r ri i hCi hri
          have h2 := hdec.disj r rj j hCj hrj
          exact absurd (h1.symm.trans h2) hsame

end ConnectedComponentFactorization

/-! ## Section 4: Hard-Core Polymer Gas, Mayer Expansion, Bonferroni & R-Operation -/

section PolymerGasAndMayer

variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]

/-- Hard-core indicator `∏_{i, j ∈ S, i < j} (if compat i j then 1 else 0)`. -/
def hardCoreInd (m : Nat) (compat : Fin m → Fin m → Bool) (S : Fin m → Bool) : K :=
  fprod m (fun i => fprod m (fun j =>
    if i.val < j.val && S i && S j && !(compat i j) then (0 : K) else 1))

/-- Exact hard-core polymer partition function `Z(z) = ∑_{S compat} ∏_{i ∈ S} z_i`. -/
def polymerZ (m : Nat) (compat : Fin m → Fin m → Bool) (z : Fin m → K) : K :=
  subsetSum m (fun S => hardCoreInd m compat S * subsetProd m z S)

private theorem hardCoreInd_snoc_false {m : Nat} (compat : Fin (m + 1) → Fin (m + 1) → Bool)
    (S : Fin m → Bool) :
    hardCoreInd (K := K) (m + 1) compat (snocBool S false) =
    hardCoreInd (K := K) m (fun i j => compat i.castSucc j.castSucc) S := by
  unfold hardCoreInd
  rw [fprod_succ_eq]
  have hlast_row :
      fprod (m + 1) (fun j =>
        if m < j.val && snocBool S false ⟨m, Nat.lt_succ_self m⟩ && snocBool S false j &&
           !(compat ⟨m, Nat.lt_succ_self m⟩ j) then (0 : K) else 1) = 1 := by
    refine Eq.trans (fprod_congr fun j => ?_) (fprod_one (m + 1))
    rw [snocBool_last]; simp
  rw [hlast_row]
  have hrows :
      fprod m (fun i =>
        fprod (m + 1) (fun j =>
          if i.castSucc.val < j.val && snocBool S false i.castSucc && snocBool S false j &&
             !(compat i.castSucc j) then (0 : K) else 1)) =
      fprod m (fun i =>
        fprod m (fun j =>
          if i.val < j.val && S i && S j && !(compat i.castSucc j.castSucc) then (0 : K) else 1)) := by
    apply fprod_congr
    intro i
    rw [fprod_succ_eq, snocBool_last]
    have hpref : fprod m (fun j =>
        if i.castSucc.val < j.castSucc.val && snocBool S false i.castSucc &&
           snocBool S false j.castSucc && !(compat i.castSucc j.castSucc) then (0 : K) else 1) =
        fprod m (fun j =>
        if i.val < j.val && S i && S j && !(compat i.castSucc j.castSucc) then (0 : K) else 1) :=
      fprod_congr (fun j => by rw [snocBool_castSucc, snocBool_castSucc]; rfl)
    rw [hpref]
    simp
    grind
  rw [hrows]
  grind

private theorem hardCoreInd_snoc_true {m : Nat} (compat : Fin (m + 1) → Fin (m + 1) → Bool)
    (S : Fin m → Bool) :
    hardCoreInd (K := K) (m + 1) compat (snocBool S true) =
    hardCoreInd (K := K) m (fun i j => compat i.castSucc j.castSucc) S *
    fprod m (fun i => if S i && !(compat i.castSucc ⟨m, Nat.lt_succ_self m⟩) then (0 : K) else 1) := by
  unfold hardCoreInd
  rw [fprod_succ_eq]
  have hlast_row :
      fprod (m + 1) (fun j =>
        if m < j.val && snocBool S true ⟨m, Nat.lt_succ_self m⟩ && snocBool S true j &&
           !(compat ⟨m, Nat.lt_succ_self m⟩ j) then (0 : K) else 1) = 1 := by
    refine Eq.trans (fprod_congr fun j => ?_) (fprod_one (m + 1))
    have hnot : ¬ (m < j.val) := Nat.not_lt.mpr (Nat.lt_succ_iff.mp j.isLt)
    simp [hnot]
  rw [hlast_row]
  have hrows :
      fprod m (fun i =>
        fprod (m + 1) (fun j =>
          if i.castSucc.val < j.val && snocBool S true i.castSucc && snocBool S true j &&
             !(compat i.castSucc j) then (0 : K) else 1)) =
      fprod m (fun i =>
        fprod m (fun j =>
          if i.val < j.val && S i && S j && !(compat i.castSucc j.castSucc) then (0 : K) else 1) *
        (if S i && !(compat i.castSucc ⟨m, Nat.lt_succ_self m⟩) then (0 : K) else 1)) := by
    apply fprod_congr
    intro i
    rw [fprod_succ_eq]
    have hpref : fprod m (fun j =>
        if i.castSucc.val < j.castSucc.val && snocBool S true i.castSucc &&
           snocBool S true j.castSucc && !(compat i.castSucc j.castSucc) then (0 : K) else 1) =
        fprod m (fun j =>
        if i.val < j.val && S i && S j && !(compat i.castSucc j.castSucc) then (0 : K) else 1) :=
      fprod_congr (fun j => by rw [snocBool_castSucc, snocBool_castSucc]; rfl)
    have htail :
        (if i.castSucc.val < (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).val &&
            snocBool S true i.castSucc && snocBool S true ⟨m, Nat.lt_succ_self m⟩ &&
            !(compat i.castSucc ⟨m, Nat.lt_succ_self m⟩) then (0 : K) else 1) =
        (if S i && !(compat i.castSucc ⟨m, Nat.lt_succ_self m⟩) then (0 : K) else 1) := by
      rw [snocBool_castSucc, snocBool_last]
      have hlt : i.val < m := i.isLt
      simp [hlt]
    rw [hpref, htail]
  rw [hrows, fprod_mul]
  grind

/-- **Theorem 1.8 (Exact Gruber–Kunz / Mayer 1-Polymer Conditioning Recursion):**
Conditioning on the presence or absence of the last polymer `p = ⟨m, _⟩` splits
the exact hard-core partition function as
`Z_{m+1}(z) = Z_m(z_{\setminus p}) + z_p · Z_m(z_{\mathrm{compat}(p)})`. -/
theorem polymer_gas_one_step_recursion (m : Nat)
    (compat : Fin (m + 1) → Fin (m + 1) → Bool) (z : Fin (m + 1) → K) :
    polymerZ (m + 1) compat z =
      polymerZ m (fun i j => compat i.castSucc j.castSucc) (fun i => z i.castSucc) +
      z ⟨m, Nat.lt_succ_self m⟩ *
        polymerZ m (fun i j => compat i.castSucc j.castSucc)
          (fun i => if compat i.castSucc ⟨m, Nat.lt_succ_self m⟩ then z i.castSucc else 0) := by
  unfold polymerZ
  rw [subsetSum_succ_eq]
  have hfalse :
      subsetSum m (fun S => hardCoreInd (m + 1) compat (snocBool S false) *
        subsetProd (m + 1) z (snocBool S false)) =
      subsetSum m (fun S => hardCoreInd m (fun i j => compat i.castSucc j.castSucc) S *
        subsetProd m (fun i => z i.castSucc) S) := by
    apply subsetSum_congr
    intro S
    rw [hardCoreInd_snoc_false]
    unfold subsetProd
    rw [fprod_succ_eq, snocBool_last]
    have hc : fprod m (fun i => if snocBool S false i.castSucc then z i.castSucc else 1) =
        fprod m (fun i => if S i then z i.castSucc else 1) :=
      fprod_congr (fun i => by rw [snocBool_castSucc])
    rw [hc]; simp; grind
  have htrue :
      subsetSum m (fun S => hardCoreInd (m + 1) compat (snocBool S true) *
        subsetProd (m + 1) z (snocBool S true)) =
      z ⟨m, Nat.lt_succ_self m⟩ *
      subsetSum m (fun S => hardCoreInd m (fun i j => compat i.castSucc j.castSucc) S *
        subsetProd m (fun i => if compat i.castSucc ⟨m, Nat.lt_succ_self m⟩ then z i.castSucc else 0) S) := by
    rw [← subsetSum_mul_left]
    apply subsetSum_congr
    intro S
    rw [hardCoreInd_snoc_true]
    unfold subsetProd
    rw [fprod_succ_eq, snocBool_last]
    have hc : fprod m (fun i => if snocBool S true i.castSucc then z i.castSucc else 1) =
        fprod m (fun i => if S i then z i.castSucc else 1) :=
      fprod_congr (fun i => by rw [snocBool_castSucc])
    rw [hc]
    simp only [↓reduceIte]
    have hmerge :
        fprod m (fun i => if S i && !(compat i.castSucc ⟨m, Nat.lt_succ_self m⟩) then (0 : K) else 1) *
        fprod m (fun i => if S i then z i.castSucc else 1) =
        fprod m (fun i => if S i then (if compat i.castSucc ⟨m, Nat.lt_succ_self m⟩ then z i.castSucc else 0) else 1) := by
      rw [← fprod_mul]
      apply fprod_congr
      intro i
      cases hSi : S i <;> cases hci : compat i.castSucc ⟨m, Nat.lt_succ_self m⟩ <;> simp <;> grind
    calc
      hardCoreInd (K := K) m (fun i j => compat i.castSucc j.castSucc) S *
        fprod m (fun i => if S i && !(compat i.castSucc ⟨m, Nat.lt_succ_self m⟩) then (0 : K) else 1) *
        (fprod m (fun i => if S i then z i.castSucc else 1) * z ⟨m, Nat.lt_succ_self m⟩)
          = z ⟨m, Nat.lt_succ_self m⟩ *
            (hardCoreInd (K := K) m (fun i j => compat i.castSucc j.castSucc) S *
              (fprod m (fun i => if S i && !(compat i.castSucc ⟨m, Nat.lt_succ_self m⟩) then (0 : K) else 1) *
               fprod m (fun i => if S i then z i.castSucc else 1))) := by grind
      _ = z ⟨m, Nat.lt_succ_self m⟩ *
            (hardCoreInd (K := K) m (fun i j => compat i.castSucc j.castSucc) S *
              fprod m (fun i => if S i then (if compat i.castSucc ⟨m, Nat.lt_succ_self m⟩ then z i.castSucc else 0) else 1)) := by
            rw [hmerge]
  rw [hfalse, htrue]

/-- **Theorem 1.9 (Exact Alternating Mayer Spanning-Subgraph Expansion):**
For any edge set `Fin E` with incompatibility weights `I : Fin E → K`,
`∏_{e} (1 - I_e) = ∑_{H ⊆ E} ∏_{e ∈ H} (-I_e)`. -/
theorem mayer_alternating_subgraph_expansion (E : Nat) (I : Fin E → K) :
    fprod E (fun e => 1 - I e) =
    subsetSum E (fun H => fprod E (fun e => if H e then -I e else 1)) := by
  have hrewrite : fprod E (fun e => 1 - I e) = fprod E (fun e => 1 + (-I e)) :=
    fprod_congr (fun e => by grind)
  rw [hrewrite, small_large_partition_of_unity_expansion]
  rfl

/-- **Theorem 1.10 (First-Order Weierstrass / Bonferroni Lower Bound):**
For `0 ≤ I_e ≤ 1`, `1 - ∑_e I_e ≤ ∏_e (1 - I_e)`. -/
theorem bonferroni_first_order_lower (E : Nat) (I : Fin E → K)
    (h0 : ∀ e, 0 ≤ I e) (h1 : ∀ e, I e ≤ 1) :
    1 - fsum E I ≤ fprod E (fun e => 1 - I e) := by
  induction E with
  | zero => rw [fsum_zero_eq, fprod_zero_eq]; grind
  | succ E ih =>
    rw [fsum_succ_eq, fprod_succ_eq]
    have hih := ih (fun e => I e.castSucc) (fun e => h0 e.castSucc) (fun e => h1 e.castSucc)
    have hlast0 := h0 ⟨E, Nat.lt_succ_self E⟩
    have hlast1 := h1 ⟨E, Nat.lt_succ_self E⟩
    have hmul := mul_le_mul_of_nonneg_right hih (by grind : 0 ≤ 1 - I ⟨E, Nat.lt_succ_self E⟩)
    have hprod_nonneg : 0 ≤ fsum E (fun e => I e.castSucc) * I ⟨E, Nat.lt_succ_self E⟩ :=
      mul_nonneg_of (fsum_nonneg (fun e => h0 e.castSucc)) hlast0
    grind

/-- **Theorem 1.11 (Second-Order Mayer / Bonferroni Upper Bound):**
For `0 ≤ I_e ≤ 1`, `∏_e (1 - I_e) ≤ 1 - ∑_e I_e + ∑_{e₁ < e₂} I_{e₁} I_{e₂}`. -/
theorem bonferroni_second_order_upper (E : Nat) (I : Fin E → K)
    (h0 : ∀ e, 0 ≤ I e) (h1 : ∀ e, I e ≤ 1) :
    fprod E (fun e => 1 - I e) ≤
      1 - fsum E I + fsum E (fun e₁ => fsum E (fun e₂ => if e₁.val < e₂.val then I e₁ * I e₂ else 0)) := by
  induction E with
  | zero => rw [fprod_zero_eq, fsum_zero_eq, fsum_zero_eq]; grind
  | succ E ih =>
    rw [fprod_succ_eq, fsum_succ_eq, fsum_succ_eq]
    have hih := ih (fun e => I e.castSucc) (fun e => h0 e.castSucc) (fun e => h1 e.castSucc)
    have hlast0 := h0 ⟨E, Nat.lt_succ_self E⟩
    have hlast1 := h1 ⟨E, Nat.lt_succ_self E⟩
    have hmul := mul_le_mul_of_nonneg_right hih (by grind : 0 ≤ 1 - I ⟨E, Nat.lt_succ_self E⟩)
    have hinner_last :
        fsum (E + 1) (fun e₂ => if E < e₂.val then I ⟨E, Nat.lt_succ_self E⟩ * I e₂ else 0) = 0 := by
      have hz : ∀ e₂ : Fin (E + 1),
          (if E < e₂.val then I ⟨E, Nat.lt_succ_self E⟩ * I e₂ else 0) = 0 := by
        intro e₂
        have hnot : ¬ (E < e₂.val) := Nat.not_lt.mpr (Nat.lt_succ_iff.mp e₂.isLt)
        exact if_neg_K hnot
      rw [fsum_congr hz, fsum_zero]
    have hdouble :
        fsum E (fun e₁ => fsum (E + 1) (fun e₂ => if e₁.castSucc.val < e₂.val then I e₁.castSucc * I e₂ else 0)) =
        fsum E (fun e₁ => fsum E (fun e₂ => if e₁.val < e₂.val then I e₁.castSucc * I e₂.castSucc else 0)) +
        fsum E (fun e₁ => I e₁.castSucc) * I ⟨E, Nat.lt_succ_self E⟩ := by
      have hrow : ∀ e₁ : Fin E,
          fsum (E + 1) (fun e₂ => if e₁.castSucc.val < e₂.val then I e₁.castSucc * I e₂ else 0) =
          fsum E (fun e₂ => if e₁.val < e₂.val then I e₁.castSucc * I e₂.castSucc else 0) +
          I e₁.castSucc * I ⟨E, Nat.lt_succ_self E⟩ := by
        intro e₁
        rw [fsum_succ_eq]
        have hlt : e₁.val < E := e₁.isLt
        have hlt' : e₁.castSucc.val < (⟨E, Nat.lt_succ_self E⟩ : Fin (E + 1)).val := hlt
        rw [if_pos_K hlt']
        rfl
      rw [fsum_congr hrow, fsum_add, fsum_mul_right]
    have hpair_nonneg :
        0 ≤ fsum E (fun e₁ => fsum E (fun e₂ => if e₁.val < e₂.val then I e₁.castSucc * I e₂.castSucc else 0)) := by
      apply fsum_nonneg; intro e₁; apply fsum_nonneg; intro e₂
      by_cases hlt : e₁.val < e₂.val
      · rw [if_pos_K hlt]; exact mul_nonneg_of (h0 e₁.castSucc) (h0 e₂.castSucc)
      · rw [if_neg_K hlt]; exact le_refl_K 0
    have hdrop :
        0 ≤ fsum E (fun e₁ => fsum E (fun e₂ => if e₁.val < e₂.val then I e₁.castSucc * I e₂.castSucc else 0)) *
            I ⟨E, Nat.lt_succ_self E⟩ :=
      mul_nonneg_of hpair_nonneg hlast0
    dsimp only at hinner_last hdouble ⊢
    rw [hinner_last, hdouble]
    grind

/-- **Theorem 1.12 (Balaban–Dimock R-Operation Normalization & Perturbation Stability):**
Sector-preserving substitution `Z_reg(Ω) = Z_orig(Ω)` leaves the total partition
function strictly invariant; sectorwise errors `|Z_reg(Ω) - Z_orig(Ω)| ≤ ε(Ω)`
satisfy `|Z_reg - Z_orig| ≤ ∑_Ω ε(Ω)`. -/
theorem r_operation_normalization_and_stability [DecidableLE K] (n : Nat)
    (Z_orig Z_reg ε : (Fin n → Bool) → K)
    (hbound : ∀ Ω, absK (Z_reg Ω - Z_orig Ω) ≤ ε Ω) :
    absK (subsetSum n Z_reg - subsetSum n Z_orig) ≤ subsetSum n ε := by
  have hdiff : subsetSum n Z_reg - subsetSum n Z_orig =
      subsetSum n (fun Ω => Z_reg Ω - Z_orig Ω) := by
    have hneg : ∀ Ω, Z_reg Ω - Z_orig Ω = Z_reg Ω + (-Z_orig Ω) := fun _ => by grind
    have h1 : subsetSum n (fun Ω => -Z_orig Ω) = -subsetSum n Z_orig := by
      have : ∀ Ω, -Z_orig Ω = (-1 : K) * Z_orig Ω := fun _ => by grind
      rw [subsetSum_congr this, subsetSum_mul_left]; grind
    rw [subsetSum_congr hneg, subsetSum_add, h1]; grind
  rw [hdiff]
  have h1 := absK_subsetSum_le n (fun Ω => Z_reg Ω - Z_orig Ω)
  have h2 := subsetSum_le hbound
  grind

/-- **Theorem 1.13 (Polymer Partition Monotonicity & Non-Empty Large-Field Envelope):**
For non-negative activities `0 ≤ z_i ≤ z'_i`,
`Z_poly(z) ≤ Z_poly(z') ≤ ∏_i (1 + z'_i)`. -/
theorem polymer_partition_monotone_and_large_field_envelope (m : Nat)
    (compat : Fin m → Fin m → Bool) (z z' : Fin m → K)
    (hz0 : ∀ i, 0 ≤ z i) (hzz' : ∀ i, z i ≤ z' i) :
    polymerZ m compat z ≤ polymerZ m compat z' ∧
    polymerZ m compat z' ≤ fprod m (fun i => 1 + z' i) := by
  have hhc01 : ∀ S : Fin m → Bool,
      (0 : K) ≤ hardCoreInd (K := K) m compat S ∧ hardCoreInd (K := K) m compat S ≤ 1 := by
    intro S
    unfold hardCoreInd
    have hcell : ∀ i j : Fin m,
        (0 : K) ≤ (if i.val < j.val && S i && S j && !(compat i j) then (0 : K) else 1) ∧
        (if i.val < j.val && S i && S j && !(compat i j) then (0 : K) else 1) ≤ 1 := by
      intro i j
      split
      · have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
        exact ⟨le_refl_K 0, by grind⟩
      · have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
        exact ⟨by grind, le_refl_K 1⟩
    constructor
    · exact fprod_nonneg (fun i => fprod_nonneg (fun j => (hcell i j).1))
    · have hle : fprod m (fun i => fprod m (fun j =>
          if i.val < j.val && S i && S j && !(compat i j) then (0 : K) else 1)) ≤
          fprod m (fun _ => (1 : K)) :=
        fprod_le_fprod (fun i => fprod_nonneg (fun j => (hcell i j).1)) (fun i => by
          have := fprod_le_fprod (fun j => (hcell i j).1) (fun j => (hcell i j).2)
          rw [fprod_one] at this
          exact this)
      rw [fprod_one] at hle
      exact hle
  constructor
  · unfold polymerZ
    apply subsetSum_le
    intro S
    have hsp : subsetProd m z S ≤ subsetProd m z' S := by
      unfold subsetProd
      apply fprod_le_fprod
      · intro i; cases S i <;> simp
        · have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one; grind
        · exact hz0 i
      · intro i; cases S i
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact le_refl_K 1
        · simp only [↓reduceIte]; exact hzz' i
    exact mul_le_mul_of_nonneg_left hsp (hhc01 S).1
  · rw [small_large_partition_of_unity_expansion]
    unfold polymerZ
    apply subsetSum_le
    intro S
    have hsp0 : 0 ≤ subsetProd m z' S := by
      unfold subsetProd
      apply fprod_nonneg
      intro i; cases S i <;> simp
      · have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one; grind
      · have := hz0 i; have := hzz' i; grind
    have hle := mul_le_mul_of_nonneg_right (hhc01 S).2 hsp0
    have heq : subsetProd m z' S = sectorWeight m (fun _ => 1) z' S := rfl
    rw [heq] at hle
    grind

end PolymerGasAndMayer

end BalabanDimockStructure
