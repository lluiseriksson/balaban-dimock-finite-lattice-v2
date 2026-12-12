import SmallLargePolymerPartition

/-!
# Module 2: Exact Finite-Cube Discrete Oscillation, Averaging & Discrete L2 Poincare Inequalities

Standalone zero-Mathlib Lean 4.36.0 formalization of:
1. 1D path telescoping, exact coordinatewise deviation from block average, sharpened
   half-diameter bound `|f(x) - bar(f)| <= ((L-1)/2) M`, and exact linear-ramp attainment.
2. General d-dimensional finite cube `Q_{L,d} = (Fin d -> Fin L)` pairwise oscillation
   `|A(x) - A(y)| <= d (L-1) M`, sharpened block-averaging oscillation
   `|A(x) - bar(A)| <= (d(L-1)/2) M`, and exact corner-ramp attainment.
3. Exact Lagrange pairwise variance identity, exact spectral Poincare constants for
   `L = 2` (`C_P = 1/2`), `L = 3` (`C_P = 1`), exact irrational algebraic spectral
   characterization for `L = 4` (`lambda_1 = 2 - sqrt(2)` purely over `K`), and
   general-`L` sharp `L^2/8` path Poincare inequality.
4. General Cartesian-product Poincare tensorization theorem and dimension-independent
   discrete `L^2` cube Poincare constants for `Q_{L,d}` in all dimensions `d >= 1`.
5. Analytic supremum-to-oscillation factor-2 bridge and exact saturation witness.
-/

namespace BalabanDimockStructure

set_option linter.unusedSectionVars false

section NatEmbedding

variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]

theorem sub_one_mul_self (v : K) : v - (1 : K) * v = 0 := by grind
theorem zero_mul_le_self (a : K) : (0 : K) ≤ (0 : K) * a := by grind

/-- Canonical embedding `Nat -> K`. -/
def natToK : Nat → K
  | 0 => 0
  | n + 1 => natToK n + 1

theorem natToK_zero : (natToK 0 : K) = 0 := rfl
theorem natToK_succ (n : Nat) : (natToK (n + 1) : K) = natToK n + 1 := rfl
theorem natToK_one : (natToK 1 : K) = 1 := by rw [natToK_succ, natToK_zero]; grind
theorem natToK_two : (natToK 2 : K) = 2 := by rw [natToK_succ, natToK_one]; grind
theorem natToK_three : (natToK 3 : K) = 3 := by rw [natToK_succ, natToK_two]; grind
theorem natToK_four : (natToK 4 : K) = 4 := by rw [natToK_succ, natToK_three]; grind

theorem natToK_add (a b : Nat) : (natToK (a + b) : K) = natToK a + natToK b := by
  induction b with
  | zero => rw [Nat.add_zero, natToK_zero]; grind
  | succ b ih => rw [Nat.add_succ, natToK_succ, natToK_succ, ih]; grind

theorem natToK_mul (a b : Nat) : (natToK (a * b) : K) = natToK a * natToK b := by
  induction b with
  | zero => rw [Nat.mul_zero, natToK_zero]; grind
  | succ b ih => rw [Nat.mul_succ, natToK_add, natToK_succ, ih]; grind

theorem natToK_nonneg (n : Nat) : (0 : K) ≤ natToK n := by
  induction n with
  | zero => exact le_refl_K 0
  | succ n ih =>
    rw [natToK_succ]
    have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
    grind

theorem natToK_pos (n : Nat) (h : 0 < n) : (0 : K) < natToK n := by
  cases n with
  | zero => exact absurd h (Nat.lt_irrefl 0)
  | succ k =>
    rw [natToK_succ]
    have hk := natToK_nonneg (K := K) k
    have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
    grind

theorem natToK_mono {a b : Nat} (h : a ≤ b) : (natToK a : K) ≤ natToK b := by
  have heq : b = a + (b - a) := (Nat.add_sub_cancel' h).symm
  rw [heq, natToK_add]
  have hn := natToK_nonneg (K := K) (b - a)
  grind

theorem fsum_const (n : Nat) (c : K) : fsum n (fun _ => c) = natToK n * c := by
  induction n with
  | zero => rw [fsum_zero_eq, natToK_zero]; grind
  | succ n ih => rw [fsum_succ_eq, ih, natToK_succ]; grind

theorem fsum_one (f : Fin 1 → K) : fsum 1 f = f ⟨0, by omega⟩ := by
  rw [fsum_succ_eq, fsum_zero_eq]; grind

theorem fsum_two (f : Fin 2 → K) : fsum 2 f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  rw [fsum_succ_eq, fsum_one]; rfl

theorem fsum_three (f : Fin 3 → K) :
    fsum 3 f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ := by
  rw [fsum_succ_eq, fsum_two]; rfl

theorem fsum_four (f : Fin 4 → K) :
    fsum 4 f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ := by
  rw [fsum_succ_eq, fsum_three]; rfl

theorem fsum_nat_id (n : Nat) :
    (2 : K) * fsum n (fun i => natToK i.val) = natToK (n * (n - 1)) := by
  induction n with
  | zero => rw [fsum_zero_eq]; simp [natToK_zero]; grind
  | succ n ih =>
    rw [fsum_succ_eq]
    have hc : (fsum n fun i : Fin n => natToK (K := K) i.castSucc.val) =
        fsum n (fun i : Fin n => natToK (K := K) i.val) :=
      fsum_congr (fun _ => rfl)
    rw [hc]
    have hlast : natToK (K := K) (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).val = natToK n := rfl
    rw [hlast]
    have hmul : (2 : K) * (fsum n (fun i => natToK i.val) + natToK n) =
        natToK (n * (n - 1)) + (2 : K) * natToK n := by grind
    rw [hmul]
    have h2 : (2 : K) * natToK n = natToK (2 * n) := by rw [natToK_mul, natToK_two]
    rw [h2, ← natToK_add]
    congr 1
    cases n with
    | zero => omega
    | succ k =>
      have : (k + 1) * (k + 1 - 1) + 2 * (k + 1) = (k + 1) * k + (k + 1) * 2 := by
        have hsub : k + 1 - 1 = k := by omega
        rw [hsub, Nat.mul_comm 2 (k + 1)]
      rw [this, ← Nat.mul_add]
      have h1 : k + 1 + 1 - 1 = k + 1 := by omega
      rw [h1, Nat.mul_comm (k + 1) (k + 2)]

end NatEmbedding

/-! ## Section 1: 1D Path Oscillation, Block Averaging & Exact Attainment -/

section PathOscillation

variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]

/-- Discrete 1D path mean `bar(f) = (1/L) ∑_{i=0}^{L-1} f(i)`. -/
def pathMean (L : Nat) (f : Fin L → K) : K :=
  (natToK L)⁻¹ * fsum L f

private theorem path_telescoping_le [DecidableLE K] {L : Nat} (f : Fin L → K) (M : K)
    (hgrad : ∀ i : Nat, (hi : i + 1 < L) →
      absK (f ⟨i + 1, hi⟩ - f ⟨i, Nat.lt_of_succ_lt hi⟩) ≤ M)
    (a b : Fin L) (hab : a.val ≤ b.val) :
    absK (f b - f a) ≤ natToK (b.val - a.val) * M := by
  suffices hgen : ∀ d : Nat, ∀ (hb : a.val + d < L),
      absK (f ⟨a.val + d, hb⟩ - f a) ≤ natToK d * M by
    have hb : a.val + (b.val - a.val) < L := by omega
    have hstep := hgen (b.val - a.val) hb
    have hbeq : (⟨a.val + (b.val - a.val), hb⟩ : Fin L) = b := Fin.ext (by dsimp; omega)
    rw [hbeq] at hstep
    exact hstep
  intro d
  induction d with
  | zero =>
    intro hb
    have heq : (⟨a.val + 0, hb⟩ : Fin L) = a := Fin.ext (by dsimp)
    rw [heq, natToK_zero]
    have hz : f a - f a = 0 := by grind
    rw [hz, absK_of_nonneg (le_refl_K 0)]
    grind
  | succ d ih =>
    intro hb
    have hprev : a.val + d < L := by omega
    have h1 := ih hprev
    have h2 := hgrad (a.val + d) hb
    have hsplit : f ⟨a.val + (d + 1), hb⟩ - f a =
        (f ⟨a.val + d + 1, hb⟩ - f ⟨a.val + d, hprev⟩) + (f ⟨a.val + d, hprev⟩ - f a) := by
      have : (⟨a.val + (d + 1), hb⟩ : Fin L) = ⟨a.val + d + 1, hb⟩ := Fin.ext (by dsimp; omega)
      rw [this]; grind
    rw [hsplit, natToK_succ]
    have htri := absK_add_le
      (f ⟨a.val + d + 1, hb⟩ - f ⟨a.val + d, hprev⟩)
      (f ⟨a.val + d, hprev⟩ - f a)
    grind

/-- **Theorem 2.1 (1D Path Pairwise Oscillation Bound):**
If every adjacent difference on `Fin L` satisfies `|f(i+1) - f(i)| <= M`, then
`|f(a) - f(b)| <= (L - 1) M` for all `a, b : Fin L`. -/
theorem path_pairwise_oscillation_bound [DecidableLE K] {L : Nat} (f : Fin L → K) (M : K)
    (hM : 0 ≤ M)
    (hgrad : ∀ i : Nat, (hi : i + 1 < L) →
      absK (f ⟨i + 1, hi⟩ - f ⟨i, Nat.lt_of_succ_lt hi⟩) ≤ M)
    (a b : Fin L) :
    absK (f a - f b) ≤ natToK (L - 1) * M := by
  by_cases hab : a.val ≤ b.val
  · have h1 := path_telescoping_le f M hgrad a b hab
    have hneg : f a - f b = -(f b - f a) := by grind
    rw [hneg, absK_neg]
    have hmono : natToK (K := K) (b.val - a.val) ≤ natToK (L - 1) :=
      natToK_mono (by omega)
    have hmul := mul_le_mul_of_nonneg_right hmono hM
    grind
  · have hba : b.val ≤ a.val := by omega
    have h1 := path_telescoping_le f M hgrad b a hba
    have hmono : natToK (K := K) (a.val - b.val) ≤ natToK (L - 1) :=
      natToK_mono (by omega)
    have hmul := mul_le_mul_of_nonneg_right hmono hM
    grind

private theorem fsum_dist_from_point (L : Nat) (x : Fin L) :
    (2 : K) * fsum L (fun y => natToK (if x.val ≤ y.val then y.val - x.val else x.val - y.val)) =
    natToK (x.val * (x.val + 1) + (L - 1 - x.val) * (L - x.val)) := by
  suffices h : ∀ m : Nat, (hm : m ≤ L) →
      (2 : K) * fsum m (fun y => natToK (if x.val ≤ y.val then y.val - x.val else x.val - y.val)) =
      if m ≤ x.val then natToK (m * (2 * x.val + 1 - m))
      else natToK (x.val * (x.val + 1) + (m - 1 - x.val) * (m - x.val)) by
    have hL := h L (Nat.le_refl L)
    have hnot : ¬ (L ≤ x.val) := Nat.not_le.mpr x.isLt
    rw [if_neg_K hnot] at hL
    exact hL
  intro m hm
  induction m with
  | zero =>
    rw [fsum_zero_eq, if_pos_K (Nat.zero_le x.val)]
    simp [natToK_zero]; grind
  | succ m ih =>
    rw [fsum_succ_eq]
    have hih := ih (Nat.le_of_succ_le hm)
    have hcast :
        (fsum m fun y : Fin m =>
          natToK (K := K) (if x.val ≤ y.castSucc.val then y.castSucc.val - x.val else x.val - y.castSucc.val)) =
        fsum m (fun y : Fin m =>
          natToK (K := K) (if x.val ≤ y.val then y.val - x.val else x.val - y.val)) :=
      fsum_congr (fun _ => rfl)
    rw [hcast]
    dsimp only
    by_cases hle : m + 1 ≤ x.val
    · have hle' : m ≤ x.val := by omega
      rw [if_pos_K hle'] at hih
      rw [if_pos_K hle]
      have hnot : ¬ (x.val ≤ m) := by omega
      simp only [hnot, ↓reduceIte]
      have h2m : (2 : K) * natToK (x.val - m) = natToK (2 * (x.val - m)) := by
        rw [natToK_mul, natToK_two]
      have hmul : (2 : K) * (fsum m (fun y => natToK (if x.val ≤ y.val then y.val - x.val else x.val - y.val)) +
          natToK (x.val - m)) =
          natToK (m * (2 * x.val + 1 - m)) + natToK (2 * (x.val - m)) := by grind
      rw [hmul, ← natToK_add]
      congr 1
      have h1 : 2 * x.val + 1 - m = (2 * x.val - m) + 1 := by omega
      have h2 : 2 * x.val + 1 - (m + 1) = 2 * x.val - m := by omega
      have h3 : 2 * x.val - m = 2 * (x.val - m) + m := by omega
      rw [h1, h2, Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul, h3]
      omega
    · rw [if_neg_K hle]
      by_cases hmx : m ≤ x.val
      · have heq : m = x.val := by omega
        rw [if_pos_K hmx] at hih
        have hxm : x.val ≤ m := by omega
        simp only [hxm, ↓reduceIte]
        have hsub0 : m - x.val = 0 := by omega
        rw [hsub0, natToK_zero]
        have hstep : (2 : K) * (fsum m (fun y => natToK (if x.val ≤ y.val then y.val - x.val else x.val - y.val)) + 0) =
            natToK (m * (2 * x.val + 1 - m)) := by grind
        rw [hstep]
        congr 1
        rw [heq]
        have h1 : 2 * x.val + 1 - x.val = x.val + 1 := by omega
        have h2 : x.val + 1 - 1 - x.val = 0 := by omega
        rw [h1, h2]; omega
      · have hxm : x.val ≤ m := by omega
        rw [if_neg_K hmx] at hih
        simp only [hxm, ↓reduceIte]
        have h2m : (2 : K) * natToK (m - x.val) = natToK (2 * (m - x.val)) := by
          rw [natToK_mul, natToK_two]
        have hmul : (2 : K) * (fsum m (fun y => natToK (if x.val ≤ y.val then y.val - x.val else x.val - y.val)) +
            natToK (m - x.val)) =
            natToK (x.val * (x.val + 1) + (m - 1 - x.val) * (m - x.val)) + natToK (2 * (m - x.val)) := by grind
        rw [hmul, ← natToK_add]
        congr 1
        have h2 : m - 1 - x.val + 2 = m - x.val + 1 := by omega
        have h3 : m + 1 - 1 - x.val = m - x.val := by omega
        have h4 : m + 1 - x.val = m - x.val + 1 := by omega
        rw [h3, h4]
        calc
          x.val * (x.val + 1) + (m - 1 - x.val) * (m - x.val) + 2 * (m - x.val)
              = x.val * (x.val + 1) + ((m - 1 - x.val) + 2) * (m - x.val) := by
                rw [Nat.add_assoc, Nat.add_mul]
          _ = x.val * (x.val + 1) + (m - x.val + 1) * (m - x.val) := by rw [h2]
          _ = x.val * (x.val + 1) + (m - x.val) * (m - x.val + 1) := by
                rw [Nat.mul_comm (m - x.val + 1) (m - x.val)]

/-- **Theorem 2.2 (Sharpened Half-Diameter Path Averaging Bound):**
On any finite path `Fin L` (`L >= 1`) with gradient bound `|f(i+1) - f(i)| <= M`,
the deviation of every site from the block average satisfies the factor-2 sharpened bound
`|f(x) - bar(f)| <= ((L - 1) / 2) * M`. -/
theorem path_mean_deviation_half_diameter_bound [DecidableLE K] {L : Nat} (hL : 0 < L)
    (f : Fin L → K) (M : K) (hM : 0 ≤ M)
    (hgrad : ∀ i : Nat, (hi : i + 1 < L) →
      absK (f ⟨i + 1, hi⟩ - f ⟨i, Nat.lt_of_succ_lt hi⟩) ≤ M)
    (x : Fin L) :
    absK (f x - pathMean L f) ≤ (natToK (L - 1) * (2 : K)⁻¹) * M := by
  have hLpos : (0 : K) < natToK L := natToK_pos L hL
  have hLinv : (natToK L : K) * (natToK L)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel (by grind)
  have hdiff : natToK L * (f x - pathMean L f) = fsum L (fun y => f x - f y) := by
    unfold pathMean
    rw [fsum_sub, fsum_const]
    grind
  have habs_mul : natToK L * absK (f x - pathMean L f) = absK (fsum L (fun y => f x - f y)) := by
    rw [← absK_of_nonneg (natToK_nonneg L), ← absK_mul, hdiff]
  have hsum_bound : absK (fsum L (fun y => f x - f y)) ≤
      fsum L (fun y => natToK (if x.val ≤ y.val then y.val - x.val else x.val - y.val)) * M := by
    have h1 := absK_fsum_le L (fun y => f x - f y)
    have h2 : fsum L (fun y => absK (f x - f y)) ≤
        fsum L (fun y => natToK (if x.val ≤ y.val then y.val - x.val else x.val - y.val) * M) := by
      apply fsum_le_fsum; intro y
      by_cases hxy : x.val ≤ y.val
      · simp only [hxy, ↓reduceIte]
        have ht := path_telescoping_le f M hgrad x y hxy
        have hn : f x - f y = -(f y - f x) := by grind
        rw [hn, absK_neg]; exact ht
      · simp only [hxy, ↓reduceIte]
        exact path_telescoping_le f M hgrad y x (by omega)
    rw [fsum_mul_right] at h2
    grind
  have hdist := fsum_dist_from_point (K := K) L x
  have hquad_le : x.val * (x.val + 1) + (L - 1 - x.val) * (L - x.val) ≤ L * (L - 1) := by
    have h1 : x.val < L := x.isLt
    have hsum_id : x.val * (x.val + 1) + (L - 1 - x.val) * (L - x.val) + 2 * x.val * (L - 1 - x.val) =
        L * (L - 1) := by
      have ha : x.val + (L - 1 - x.val) = L - 1 := by omega
      have hb : L - x.val = (L - 1 - x.val) + 1 := by omega
      have hc : L = (L - 1) + 1 := by omega
      rw [hb]
      calc
        x.val * (x.val + 1) + (L - 1 - x.val) * ((L - 1 - x.val) + 1) + 2 * x.val * (L - 1 - x.val)
            = (x.val + (L - 1 - x.val)) * (x.val + (L - 1 - x.val) + 1) := by
              simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
              have hcomm : (L - 1 - x.val) * x.val = x.val * (L - 1 - x.val) := Nat.mul_comm _ _
              have h2m : 2 * x.val * (L - 1 - x.val) = x.val * (L - 1 - x.val) + x.val * (L - 1 - x.val) := by
                rw [Nat.two_mul, Nat.add_mul]
              rw [hcomm, h2m]; omega
        _ = (L - 1) * ((L - 1) + 1) := by rw [ha]
        _ = L * (L - 1) := by rw [← hc, Nat.mul_comm]
    omega
  have h2pos : (0 : K) < 2 := by
    have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one; grind
  have h2inv : (2 : K) * (2 : K)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel (by grind)
  have h2inv_pos : (0 : K) < (2 : K)⁻¹ := inv_pos_of h2pos
  have hLinv_pos : (0 : K) < (natToK L)⁻¹ := inv_pos_of hLpos
  have hsum_le :
      (2 : K) * fsum L (fun y => natToK (if x.val ≤ y.val then y.val - x.val else x.val - y.val)) ≤
      natToK L * natToK (L - 1) := by
    rw [hdist, ← natToK_mul]
    exact natToK_mono hquad_le
  have hhalf_le :
      fsum L (fun y => natToK (if x.val ≤ y.val then y.val - x.val else x.val - y.val)) ≤
      natToK L * (natToK (L - 1) * (2 : K)⁻¹) := by
    have hm := mul_le_mul_of_nonneg_left hsum_le (by grind : (0 : K) ≤ (2 : K)⁻¹)
    grind
  have hstep1 := mul_le_mul_of_nonneg_right hhalf_le hM
  have hcomb : natToK L * absK (f x - pathMean L f) ≤ natToK L * ((natToK (L - 1) * (2 : K)⁻¹) * M) := by
    grind
  have hfin := mul_le_mul_of_nonneg_left hcomb (by grind : (0 : K) ≤ (natToK L)⁻¹)
  grind

/-- **Theorem 2.3 (Exact Attainment of the Half-Diameter Path Averaging Constant):**
On the linear ramp `f_ramp(i) = i`, the mean is `(L - 1)/2` and the endpoint `x = 0`
attains `|f_ramp(0) - bar(f_ramp)| = (L - 1)/2` identically. -/
theorem path_mean_deviation_exact_attainment [DecidableLE K] {L : Nat} (hL : 0 < L) :
    let f : Fin L → K := fun i => natToK i.val
    pathMean L f = natToK (L - 1) * (2 : K)⁻¹ ∧
    absK (f ⟨0, hL⟩ - pathMean L f) = natToK (L - 1) * (2 : K)⁻¹ := by
  dsimp only
  have hLpos : (0 : K) < natToK L := natToK_pos L hL
  have hLinv : (natToK (K := K) L)⁻¹ * natToK L = 1 := Lean.Grind.Field.inv_mul_cancel (by grind)
  have h2pos : (0 : K) < 2 := by
    have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one; grind
  have h2inv : (2 : K)⁻¹ * (2 : K) = 1 := Lean.Grind.Field.inv_mul_cancel (by grind)
  have h2inv_pos : (0 : K) < (2 : K)⁻¹ := inv_pos_of h2pos
  have hsum := fsum_nat_id (K := K) L
  have hmean : pathMean L (fun i : Fin L => natToK i.val) = natToK (L - 1) * (2 : K)⁻¹ := by
    unfold pathMean
    have hmulL : natToK (K := K) (L * (L - 1)) = natToK L * natToK (L - 1) := natToK_mul L (L - 1)
    have hm : fsum L (fun i : Fin L => natToK i.val) = (2 : K)⁻¹ * (natToK L * natToK (L - 1)) := by
      have : (2 : K) * fsum L (fun i : Fin L => natToK i.val) = natToK L * natToK (L - 1) := by
        rw [hsum, hmulL]
      grind
    rw [hm]; grind
  constructor
  · exact hmean
  · rw [hmean]
    have h0 : natToK (K := K) (⟨0, hL⟩ : Fin L).val = 0 := rfl
    rw [h0]
    have hneg : (0 : K) - natToK (L - 1) * (2 : K)⁻¹ = -(natToK (L - 1) * (2 : K)⁻¹) := by grind
    rw [hneg, absK_neg]
    exact absK_of_nonneg (mul_nonneg_of (natToK_nonneg (L - 1)) (by grind))

end PathOscillation

/-! ## Section 2: General d-Dimensional Finite Cube Oscillation & Averaging -/

section CubeOscillation

variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]

/-- Append a coordinate `c : Fin L` to a `d`-tuple `x : Fin d -> Fin L`. -/
def snocCoord {d L : Nat} (x : Fin d → Fin L) (c : Fin L) : Fin (d + 1) → Fin L :=
  fun μ => if h : μ.val < d then x ⟨μ.val, h⟩ else c

theorem snocCoord_castSucc {d L : Nat} (x : Fin d → Fin L) (c : Fin L) (μ : Fin d) :
    snocCoord x c μ.castSucc = x μ := by
  unfold snocCoord; simp [μ.isLt]

theorem snocCoord_last {d L : Nat} (x : Fin d → Fin L) (c : Fin L) :
    snocCoord x c ⟨d, Nat.lt_succ_self d⟩ = c := by
  unfold snocCoord; simp

/-- Sum over all `L^d` sites of the finite cube `Q_{L,d} = (Fin d -> Fin L)`. -/
def cubeSum : (d L : Nat) → ((Fin d → Fin L) → K) → K
  | 0, _, A => A (fun μ => nomatch μ)
  | d + 1, L, A => fsum L (fun c => cubeSum d L (fun x => A (snocCoord x c)))

theorem cubeSum_zero_eq (L : Nat) (A : (Fin 0 → Fin L) → K) :
    cubeSum 0 L A = A (fun μ => nomatch μ) := rfl

theorem cubeSum_succ_eq (d L : Nat) (A : (Fin (d + 1) → Fin L) → K) :
    cubeSum (d + 1) L A = fsum L (fun c => cubeSum d L (fun x => A (snocCoord x c))) := rfl

/-- Power `a^n` in `K`. -/
def powK (a : K) : Nat → K
  | 0 => 1
  | n + 1 => powK a n * a

theorem powK_zero (a : K) : powK a 0 = 1 := rfl
theorem powK_succ (a : K) (n : Nat) : powK a (n + 1) = powK a n * a := rfl

theorem powK_pos {a : K} (ha : 0 < a) (n : Nat) : 0 < powK a n := by
  induction n with
  | zero => exact Lean.Grind.OrderedRing.zero_lt_one
  | succ n ih => exact mul_pos_of ih ha

/-- Exact block average over the `d`-dimensional cube `Q_{L,d}`. -/
def cubeMean (d L : Nat) (A : (Fin d → Fin L) → K) : K :=
  (powK (natToK L) d)⁻¹ * cubeSum d L A

theorem cubeSum_add (d L : Nat) (A B : (Fin d → Fin L) → K) :
    cubeSum d L (fun x => A x + B x) = cubeSum d L A + cubeSum d L B := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [cubeSum_succ_eq, cubeSum_succ_eq, cubeSum_succ_eq]
    have hpt : ∀ c : Fin L,
        cubeSum d L (fun x => A (snocCoord x c) + B (snocCoord x c)) =
        cubeSum d L (fun x => A (snocCoord x c)) + cubeSum d L (fun x => B (snocCoord x c)) :=
      fun c => ih (fun x => A (snocCoord x c)) (fun x => B (snocCoord x c))
    rw [fsum_congr hpt, fsum_add]

theorem cubeSum_mul_left (d L : Nat) (α : K) (A : (Fin d → Fin L) → K) :
    cubeSum d L (fun x => α * A x) = α * cubeSum d L A := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [cubeSum_succ_eq, cubeSum_succ_eq]
    have hpt : ∀ c : Fin L,
        cubeSum d L (fun x => α * A (snocCoord x c)) = α * cubeSum d L (fun x => A (snocCoord x c)) :=
      fun c => ih (fun x => A (snocCoord x c))
    rw [fsum_congr hpt, fsum_mul_left]

theorem cubeSum_const (d L : Nat) (α : K) :
    cubeSum d L (fun _ => α) = powK (natToK L) d * α := by
  induction d with
  | zero => rw [cubeSum_zero_eq, powK_zero]; grind
  | succ d ih =>
    rw [cubeSum_succ_eq, powK_succ]
    have hpt : ∀ _ : Fin L, cubeSum d L (fun _ => α) = powK (natToK L) d * α := fun _ => ih
    rw [fsum_congr hpt, fsum_const]; grind

theorem cubeMean_succ_eq {d L : Nat} (hL : 0 < L) (A : (Fin (d + 1) → Fin L) → K) :
    cubeMean (d + 1) L A = pathMean L (fun c => cubeMean d L (fun x => A (snocCoord x c))) := by
  unfold cubeMean pathMean
  rw [cubeSum_succ_eq, powK_succ, fsum_mul_left]
  have hLpos : (0 : K) < natToK L := natToK_pos L hL
  have hPpos : (0 : K) < powK (natToK L) d := powK_pos hLpos d
  have hPLpos : (0 : K) < powK (natToK L) d * natToK L := mul_pos_of hPpos hLpos
  have ha : natToK (K := K) L * (natToK L)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel (by grind)
  have hb : powK (natToK (K := K) L) d * (powK (natToK L) d)⁻¹ = 1 :=
    Lean.Grind.Field.mul_inv_cancel (by grind)
  have hc : (powK (natToK (K := K) L) d * natToK L) * (powK (natToK L) d * natToK L)⁻¹ = 1 :=
    Lean.Grind.Field.mul_inv_cancel (by grind)
  have hinv_prod : (powK (natToK (K := K) L) d * natToK L)⁻¹ =
      (natToK L)⁻¹ * (powK (natToK L) d)⁻¹ := by grind
  rw [hinv_prod]; grind

/-- Update coordinate `μ` of site `x` to `v`. -/
def updateCoord {d L : Nat} (x : Fin d → Fin L) (μ : Fin d) (v : Fin L) : Fin d → Fin L :=
  fun ν => if ν = μ then v else x ν

/-- Uniform nearest-neighbor gradient bound `|∇_e A| <= M` on `Q_{L,d}`. -/
def CubeGradBound [DecidableLE K] (d L : Nat) (A : (Fin d → Fin L) → K) (M : K) : Prop :=
  ∀ (x : Fin d → Fin L) (μ : Fin d) (i : Nat) (hi : i + 1 < L),
    absK (A (updateCoord x μ ⟨i + 1, hi⟩) - A (updateCoord x μ ⟨i, Nat.lt_of_succ_lt hi⟩)) ≤ M

private theorem cubeGradBound_slice [DecidableLE K] {d L : Nat} {A : (Fin (d + 1) → Fin L) → K} {M : K}
    (hgrad : CubeGradBound (d + 1) L A M) (c : Fin L) :
    CubeGradBound d L (fun x => A (snocCoord x c)) M := by
  intro x μ i hi
  have h1 := hgrad (snocCoord x c) μ.castSucc i hi
  have hu : ∀ v : Fin L,
      updateCoord (snocCoord x c) μ.castSucc v = snocCoord (updateCoord x μ v) c := by
    intro v; funext ν; unfold updateCoord snocCoord
    by_cases hlt : ν.val < d
    · simp only [hlt, ↓reduceDIte]
      by_cases heq : (⟨ν.val, hlt⟩ : Fin d) = μ
      · have hne : ν = μ.castSucc := Fin.ext (by
          have hv : (⟨ν.val, hlt⟩ : Fin d).val = μ.val := congrArg Fin.val heq
          exact hv)
        simp only [heq, ↓reduceIte]
        split
        · rfl
        · rename_i hcon; exact absurd hne hcon
      · have hne : ν ≠ μ.castSucc := fun hcon =>
          heq (Fin.ext (show ν.val = μ.val from congrArg Fin.val hcon))
        simp only [heq, ↓reduceIte]
        split
        · rename_i hcon; exact absurd hcon hne
        · rfl
    · have hne : ν ≠ μ.castSucc := fun hcon => hlt (by
        have hv : ν.val = μ.val := congrArg Fin.val hcon
        rw [hv]; exact μ.isLt)
      simp [hlt, hne]
  rw [hu ⟨i + 1, hi⟩, hu ⟨i, Nat.lt_of_succ_lt hi⟩] at h1
  exact h1

private theorem cubeGradBound_last [DecidableLE K] {d L : Nat} {A : (Fin (d + 1) → Fin L) → K} {M : K}
    (hgrad : CubeGradBound (d + 1) L A M) (x : Fin d → Fin L) (i : Nat) (hi : i + 1 < L) :
    absK (A (snocCoord x ⟨i + 1, hi⟩) - A (snocCoord x ⟨i, Nat.lt_of_succ_lt hi⟩)) ≤ M := by
  have h1 := hgrad (snocCoord x ⟨i, Nat.lt_of_succ_lt hi⟩) ⟨d, Nat.lt_succ_self d⟩ i hi
  have hu : ∀ v : Fin L,
      updateCoord (snocCoord x ⟨i, Nat.lt_of_succ_lt hi⟩) ⟨d, Nat.lt_succ_self d⟩ v =
      snocCoord x v := by
    intro v; funext ν; unfold updateCoord snocCoord
    by_cases hlt : ν.val < d
    · have hne : ν ≠ ⟨d, Nat.lt_succ_self d⟩ := fun h => Nat.ne_of_lt hlt (congrArg Fin.val h)
      simp [hlt, hne]
    · have heq : ν = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext (by dsimp; omega)
      simp only [hlt, ↓reduceDIte]
      split
      · rfl
      · rename_i hne2; exact absurd heq hne2
  rw [hu ⟨i + 1, hi⟩, hu ⟨i, Nat.lt_of_succ_lt hi⟩] at h1
  exact h1

private theorem absK_cubeSum_le [DecidableLE K] (d L : Nat) (A : (Fin d → Fin L) → K) :
    absK (cubeSum d L A) ≤ cubeSum d L (fun x => absK (A x)) := by
  induction d with
  | zero => exact le_refl_K _
  | succ d ih =>
    rw [cubeSum_succ_eq, cubeSum_succ_eq]
    have h1 := absK_fsum_le L (fun c => cubeSum d L (fun x => A (snocCoord x c)))
    have h2 : fsum L (fun c => absK (cubeSum d L (fun x => A (snocCoord x c)))) ≤
        fsum L (fun c => cubeSum d L (fun x => absK (A (snocCoord x c)))) :=
      fsum_le_fsum (fun c => ih (fun x => A (snocCoord x c)))
    grind

private theorem cubeSum_le {d L : Nat} {A B : (Fin d → Fin L) → K}
    (h : ∀ x, A x ≤ B x) : cubeSum d L A ≤ cubeSum d L B := by
  induction d with
  | zero => exact h _
  | succ d ih =>
    rw [cubeSum_succ_eq, cubeSum_succ_eq]
    exact fsum_le_fsum (fun c => ih (fun x => h (snocCoord x c)))

private theorem snocCoord_eta {d L : Nat} (x : Fin (d + 1) → Fin L) :
    snocCoord (fun μ : Fin d => x μ.castSucc) (x ⟨d, Nat.lt_succ_self d⟩) = x := by
  funext ν; unfold snocCoord
  by_cases hlt : ν.val < d
  · simp [hlt]
  · have heq : ν = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext (by dsimp; omega)
    split
    · rename_i hlt2; exact absurd hlt2 hlt
    · rw [heq]

/-- **Theorem 2.4 (General d-Dimensional Cube Pairwise Oscillation Bound):**
On `Q_{L,d}`, `|A(x) - A(y)| <= d (L - 1) M` for all `x, y in Q_{L,d}`. -/
theorem cube_pairwise_oscillation_bound [DecidableLE K] (d L : Nat)
    (A : (Fin d → Fin L) → K) (M : K) (hM : 0 ≤ M) (hgrad : CubeGradBound d L A M)
    (x y : Fin d → Fin L) :
    absK (A x - A y) ≤ natToK (d * (L - 1)) * M := by
  induction d with
  | zero =>
    have heq : x = y := funext (fun μ => nomatch μ)
    rw [heq]; simp [natToK_zero]
    have hz : A y - A y = 0 := by grind
    rw [hz, absK_of_nonneg (le_refl_K 0)]; grind
  | succ d ih =>
    let x' : Fin d → Fin L := fun μ => x μ.castSucc
    let y' : Fin d → Fin L := fun μ => y μ.castSucc
    let cx : Fin L := x ⟨d, Nat.lt_succ_self d⟩
    let cy : Fin L := y ⟨d, Nat.lt_succ_self d⟩
    rw [← snocCoord_eta x, ← snocCoord_eta y]
    change absK (A (snocCoord x' cx) - A (snocCoord y' cy)) ≤ natToK ((d + 1) * (L - 1)) * M
    have hsplit : A (snocCoord x' cx) - A (snocCoord y' cy) =
        (A (snocCoord x' cx) - A (snocCoord x' cy)) +
        (A (snocCoord x' cy) - A (snocCoord y' cy)) := by grind
    rw [hsplit]
    have htri := absK_add_le
      (A (snocCoord x' cx) - A (snocCoord x' cy))
      (A (snocCoord x' cy) - A (snocCoord y' cy))
    have hlast : absK (A (snocCoord x' cx) - A (snocCoord x' cy)) ≤ natToK (L - 1) * M :=
      path_pairwise_oscillation_bound (fun c => A (snocCoord x' c)) M hM
        (fun i hi => cubeGradBound_last hgrad x' i hi) cx cy
    have hslice : absK (A (snocCoord x' cy) - A (snocCoord y' cy)) ≤ natToK (d * (L - 1)) * M :=
      ih (fun z => A (snocCoord z cy)) (cubeGradBound_slice hgrad cy) x' y'
    have hnat : (d + 1) * (L - 1) = d * (L - 1) + (L - 1) := by rw [Nat.add_mul, Nat.one_mul]
    rw [hnat, natToK_add]
    grind

/-- **Theorem 2.5 (Sharpened d-Dimensional Cube Block-Averaging Bound):**
On `Q_{L,d}` (`L >= 1`), every site deviates from the block average by at most
`|A(x) - bar(A)| <= (d (L - 1) / 2) * M`
(strictly sharper by factor 2 than the diameter bound). -/
theorem cube_averaging_half_diameter_bound [DecidableLE K] (d : Nat) {L : Nat} (hL : 0 < L)
    (A : (Fin d → Fin L) → K) (M : K) (hM : 0 ≤ M) (hgrad : CubeGradBound d L A M)
    (x : Fin d → Fin L) :
    absK (A x - cubeMean d L A) ≤ (natToK (d * (L - 1)) * (2 : K)⁻¹) * M := by
  induction d with
  | zero =>
    unfold cubeMean
    rw [cubeSum_zero_eq, powK_zero]
    have h1inv : (1 : K)⁻¹ = 1 := by
      have h1 : (1 : K) * (1 : K)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel (by
        have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one; grind)
      grind
    have hx : x = (fun μ => nomatch μ) := funext (fun μ => nomatch μ)
    rw [hx, h1inv, sub_one_mul_self, absK_of_nonneg (le_refl_K 0)]
    simp only [Nat.zero_mul, natToK_zero]
    have h0m : (0 : K) * (2 : K)⁻¹ * M = (0 : K) * ((2 : K)⁻¹ * M) := by
      clear A x hx hgrad h1inv; grind
    rw [h0m]
    exact zero_mul_le_self _
  | succ d ih =>
    let x' : Fin d → Fin L := fun μ => x μ.castSucc
    let cx : Fin L := x ⟨d, Nat.lt_succ_self d⟩
    rw [← snocCoord_eta x, cubeMean_succ_eq hL]
    change absK (A (snocCoord x' cx) - pathMean L (fun c => cubeMean d L (fun z => A (snocCoord z c)))) ≤
      (natToK ((d + 1) * (L - 1)) * (2 : K)⁻¹) * M
    let g : Fin L → K := fun c => cubeMean d L (fun z => A (snocCoord z c))
    have hsplit : A (snocCoord x' cx) - pathMean L g =
        (A (snocCoord x' cx) - g cx) + (g cx - pathMean L g) := by grind
    rw [hsplit]
    have htri := absK_add_le (A (snocCoord x' cx) - g cx) (g cx - pathMean L g)
    have hslice : absK (A (snocCoord x' cx) - g cx) ≤ (natToK (d * (L - 1)) * (2 : K)⁻¹) * M :=
      ih (fun z => A (snocCoord z cx)) (cubeGradBound_slice hgrad cx) x'
    have hg_grad : ∀ i : Nat, (hi : i + 1 < L) →
        absK (g ⟨i + 1, hi⟩ - g ⟨i, Nat.lt_of_succ_lt hi⟩) ≤ M := by
      intro i hi
      unfold g cubeMean
      have hPpos : (0 : K) < powK (natToK L) d := powK_pos (natToK_pos L hL) d
      have hPinv : (0 : K) < (powK (natToK L) d)⁻¹ := inv_pos_of hPpos
      have hPmul : (powK (natToK (K := K) L) d)⁻¹ * powK (natToK L) d = 1 :=
        Lean.Grind.Field.inv_mul_cancel (by grind)
      have hsub : (powK (natToK L) d)⁻¹ * cubeSum d L (fun z => A (snocCoord z ⟨i + 1, hi⟩)) -
          (powK (natToK L) d)⁻¹ * cubeSum d L (fun z => A (snocCoord z ⟨i, Nat.lt_of_succ_lt hi⟩)) =
          (powK (natToK L) d)⁻¹ *
            cubeSum d L (fun z => A (snocCoord z ⟨i + 1, hi⟩) - A (snocCoord z ⟨i, Nat.lt_of_succ_lt hi⟩)) := by
        have hneg : cubeSum d L (fun z => -A (snocCoord z ⟨i, Nat.lt_of_succ_lt hi⟩)) =
            -cubeSum d L (fun z => A (snocCoord z ⟨i, Nat.lt_of_succ_lt hi⟩)) := by
          have : (fun z => -A (snocCoord z ⟨i, Nat.lt_of_succ_lt hi⟩)) =
              (fun z => (-1 : K) * A (snocCoord z ⟨i, Nat.lt_of_succ_lt hi⟩)) := by
            funext z; grind
          rw [this, cubeSum_mul_left]; grind
        have hcs : cubeSum d L (fun z => A (snocCoord z ⟨i + 1, hi⟩) - A (snocCoord z ⟨i, Nat.lt_of_succ_lt hi⟩)) =
            cubeSum d L (fun z => A (snocCoord z ⟨i + 1, hi⟩)) -
            cubeSum d L (fun z => A (snocCoord z ⟨i, Nat.lt_of_succ_lt hi⟩)) := by
          have : (fun z => A (snocCoord z ⟨i + 1, hi⟩) - A (snocCoord z ⟨i, Nat.lt_of_succ_lt hi⟩)) =
              (fun z => A (snocCoord z ⟨i + 1, hi⟩) + (-A (snocCoord z ⟨i, Nat.lt_of_succ_lt hi⟩))) := by
            funext z; grind
          rw [this, cubeSum_add, hneg]; grind
        rw [hcs]; grind
      rw [hsub, absK_mul, absK_of_nonneg (by grind : (0 : K) ≤ (powK (natToK L) d)⁻¹)]
      have hc1 := absK_cubeSum_le d L (fun z => A (snocCoord z ⟨i + 1, hi⟩) - A (snocCoord z ⟨i, Nat.lt_of_succ_lt hi⟩))
      have hc2 : cubeSum d L (fun z => absK (A (snocCoord z ⟨i + 1, hi⟩) - A (snocCoord z ⟨i, Nat.lt_of_succ_lt hi⟩))) ≤
          cubeSum d L (fun _ => M) :=
        cubeSum_le (fun z => cubeGradBound_last hgrad z i hi)
      rw [cubeSum_const] at hc2
      have hcomb_cs : absK (cubeSum d L (fun z => A (snocCoord z ⟨i + 1, hi⟩) - A (snocCoord z ⟨i, Nat.lt_of_succ_lt hi⟩))) ≤
          powK (natToK L) d * M := by grind
      have hle := mul_le_mul_of_nonneg_left hcomb_cs (by grind : (0 : K) ≤ (powK (natToK L) d)⁻¹)
      grind
    have hpath := path_mean_deviation_half_diameter_bound hL g M hM hg_grad cx
    have hnat : (d + 1) * (L - 1) = d * (L - 1) + (L - 1) := by rw [Nat.add_mul, Nat.one_mul]
    rw [hnat, natToK_add]
    grind

/-- **Theorem 2.6 (Exact Attainment of the d-Dimensional Cube Averaging Bound):**
On the coordinate-sum ramp `A_ramp(x) = ∑_{μ=0}^{d-1} x_μ`, `bar(A_ramp) = d(L-1)/2`
and at the origin `x = 0`, `|A_ramp(0) - bar(A_ramp)| = d(L-1)/2` identically. -/
theorem cube_averaging_exact_attainment [DecidableLE K] (d : Nat) {L : Nat} (hL : 0 < L) :
    let A : (Fin d → Fin L) → K := fun x => fsum d (fun μ => natToK (x μ).val)
    cubeMean d L A = natToK (d * (L - 1)) * (2 : K)⁻¹ ∧
    absK (A (fun _ => ⟨0, hL⟩) - cubeMean d L A) = natToK (d * (L - 1)) * (2 : K)⁻¹ := by
  dsimp only
  have h2pos : (0 : K) < 2 := by
    have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one; grind
  have h2inv_pos : (0 : K) < (2 : K)⁻¹ := inv_pos_of h2pos
  have hmean : cubeMean d L (fun x => fsum d (fun μ => natToK (x μ).val)) =
      natToK (d * (L - 1)) * (2 : K)⁻¹ := by
    induction d with
    | zero =>
      unfold cubeMean
      rw [cubeSum_zero_eq, powK_zero, fsum_zero_eq]; simp [natToK_zero]; grind
    | succ d ih =>
      rw [cubeMean_succ_eq hL]
      have hslice : ∀ c : Fin L,
          cubeMean d L (fun x => fsum (d + 1) (fun μ => natToK (snocCoord x c μ).val)) =
          natToK (d * (L - 1)) * (2 : K)⁻¹ + natToK c.val := by
        intro c
        have hpt : (fun x : Fin d → Fin L => fsum (d + 1) (fun μ => natToK (K := K) (snocCoord x c μ).val)) =
            (fun x => fsum d (fun μ => natToK (K := K) (x μ).val) + natToK (K := K) c.val) := by
          funext x
          rw [fsum_succ_eq, snocCoord_last]
          have hc : fsum d (fun i => natToK (K := K) (snocCoord x c i.castSucc).val) =
              fsum d (fun i => natToK (K := K) (x i).val) :=
            fsum_congr (fun i => by rw [snocCoord_castSucc])
          rw [hc]
        rw [hpt]
        unfold cubeMean
        rw [cubeSum_add, cubeSum_const]
        have hPpos : (0 : K) < powK (natToK L) d := powK_pos (natToK_pos L hL) d
        have hPinv : (powK (natToK (K := K) L) d)⁻¹ * powK (natToK L) d = 1 :=
          Lean.Grind.Field.inv_mul_cancel (by grind)
        have hih' : (powK (natToK L) d)⁻¹ * cubeSum d L (fun x => fsum d (fun μ => natToK (x μ).val)) =
            natToK (d * (L - 1)) * (2 : K)⁻¹ := ih
        grind
      unfold pathMean
      rw [fsum_congr hslice, fsum_add, fsum_const]
      have hLpos : (0 : K) < natToK L := natToK_pos L hL
      have hLinv : (natToK (K := K) L)⁻¹ * natToK L = 1 := Lean.Grind.Field.inv_mul_cancel (by grind)
      have h1d := (path_mean_deviation_exact_attainment (K := K) hL).1
      unfold pathMean at h1d
      have hnat : (d + 1) * (L - 1) = d * (L - 1) + (L - 1) := by rw [Nat.add_mul, Nat.one_mul]
      rw [hnat, natToK_add]
      grind
  constructor
  · exact hmean
  · rw [hmean]
    have h0 : fsum d (fun _ : Fin d => natToK (K := K) (⟨0, hL⟩ : Fin L).val) = 0 := by
      have : (fun _ : Fin d => natToK (K := K) (⟨0, hL⟩ : Fin L).val) = (fun _ => (0 : K)) := rfl
      rw [this, fsum_zero]
    rw [h0]
    have hneg : (0 : K) - natToK (d * (L - 1)) * (2 : K)⁻¹ = -(natToK (d * (L - 1)) * (2 : K)⁻¹) := by grind
    rw [hneg, absK_neg]
    exact absK_of_nonneg (mul_nonneg_of (natToK_nonneg _) (by grind))

end CubeOscillation

/-! ## Section 3: Exact Discrete L2 Path & Cube Poincare Inequalities -/

section DiscretePoincare

variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]

/-- Unnormalized discrete `L^2` variance sum `∑_{x=0}^{L-1} (f(x) - bar(f))^2`. -/
def pathVarSum (L : Nat) (f : Fin L → K) : K :=
  fsum L (fun x => (f x - pathMean L f) * (f x - pathMean L f))

/-- Discrete 1D path Dirichlet energy `∑_{i=0}^{L-2} (f(i+1) - f(i))^2`. -/
def pathDirichlet (L : Nat) (f : Fin L → K) : K :=
  match L with
  | 0 => 0
  | m + 1 => fsum m (fun i =>
      (f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ - f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) *
      (f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ - f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))

/-- **Theorem 2.7 (Exact Lagrange Pairwise Variance Identity):**
`2 L * ∑_x (f(x) - bar(f))^2 = ∑_x ∑_y (f(x) - f(y))^2`. -/
theorem lagrange_variance_pairwise_identity {L : Nat} (hL : 0 < L) (f : Fin L → K) :
    (2 : K) * natToK L * pathVarSum L f =
    fsum L (fun x => fsum L (fun y => (f x - f y) * (f x - f y))) := by
  have hLpos : (0 : K) < natToK L := natToK_pos L hL
  have hLinv : natToK (K := K) L * (natToK L)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel (by grind)
  unfold pathVarSum pathMean
  have hLHS :
      fsum L (fun x => (f x - (natToK L)⁻¹ * fsum L f) * (f x - (natToK L)⁻¹ * fsum L f)) =
      fsum L (fun x => f x * f x) - (natToK L)⁻¹ * (fsum L f * fsum L f) := by
    have hpt : ∀ x : Fin L,
        (f x - (natToK L)⁻¹ * fsum L f) * (f x - (natToK L)⁻¹ * fsum L f) =
        f x * f x + (-(2 : K) * ((natToK L)⁻¹ * fsum L f)) * f x +
        ((natToK L)⁻¹ * fsum L f) * ((natToK L)⁻¹ * fsum L f) := by intro x; grind
    rw [fsum_congr hpt, fsum_add, fsum_add, fsum_mul_left, fsum_const]
    grind
  have hRHS :
      fsum L (fun x => fsum L (fun y => (f x - f y) * (f x - f y))) =
      (2 : K) * natToK L * fsum L (fun x => f x * f x) - (2 : K) * (fsum L f * fsum L f) := by
    have hinner : ∀ x : Fin L,
        fsum L (fun y => (f x - f y) * (f x - f y)) =
        natToK L * (f x * f x) + (-(2 : K) * fsum L f) * f x + fsum L (fun y => f y * f y) := by
      intro x
      have hpt : ∀ y : Fin L,
          (f x - f y) * (f x - f y) = (f x * f x) + (-(2 : K) * f x) * f y + f y * f y := by
        intro y; grind
      rw [fsum_congr hpt, fsum_add, fsum_add, fsum_const, fsum_mul_left]
      grind
    rw [fsum_congr hinner, fsum_add, fsum_add, fsum_mul_left, fsum_mul_left, fsum_const]
    grind
  rw [hLHS, hRHS]
  grind

/-- **Theorem 2.8 (Exact L = 2 Path Poincare Equality, `C_P(P_2) = 1/2`):**
For every `f : Fin 2 -> K`, `pathVarSum 2 f = (1/2) * pathDirichlet 2 f`. -/
theorem path_poincare_L2_exact (f : Fin 2 → K) :
    pathVarSum 2 f = (2 : K)⁻¹ * pathDirichlet 2 f := by
  have h2pos : (0 : K) < 2 := by
    have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one; grind
  have h2inv : (2 : K) * (2 : K)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel (by grind)
  unfold pathVarSum pathDirichlet pathMean
  dsimp only
  rw [fsum_two, fsum_two, fsum_one, natToK_two]
  grind

/-- **Theorem 2.9 (Exact Sharp L = 3 Path Poincare Inequality, `C_P(P_3) = 1`):**
`pathDirichlet 3 f - pathVarSum 3 f = (1/3) * (f 0 - 2 f 1 + f 2)^2 >= 0`,
with exact attainment on the antisymmetric mode `f = (-1, 0, 1)`. -/
theorem path_poincare_L3_sharp (f : Fin 3 → K) :
    pathDirichlet 3 f - pathVarSum 3 f =
      (3 : K)⁻¹ * ((f ⟨0, by omega⟩ - (2 : K) * f ⟨1, by omega⟩ + f ⟨2, by omega⟩) *
                   (f ⟨0, by omega⟩ - (2 : K) * f ⟨1, by omega⟩ + f ⟨2, by omega⟩)) ∧
    pathVarSum 3 f ≤ pathDirichlet 3 f := by
  have h3pos : (0 : K) < 3 := by
    have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one; grind
  have h3inv : (3 : K) * (3 : K)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel (by grind)
  have h3inv_pos : (0 : K) < (3 : K)⁻¹ := inv_pos_of h3pos
  have hid : pathDirichlet 3 f - pathVarSum 3 f =
      (3 : K)⁻¹ * ((f ⟨0, by omega⟩ - (2 : K) * f ⟨1, by omega⟩ + f ⟨2, by omega⟩) *
                   (f ⟨0, by omega⟩ - (2 : K) * f ⟨1, by omega⟩ + f ⟨2, by omega⟩)) := by
    unfold pathVarSum pathDirichlet pathMean
    dsimp only
    rw [fsum_three, fsum_three, fsum_two, natToK_three]
    grind
  constructor
  · exact hid
  · have hnn : 0 ≤ (3 : K)⁻¹ * ((f ⟨0, by omega⟩ - (2 : K) * f ⟨1, by omega⟩ + f ⟨2, by omega⟩) *
                                 (f ⟨0, by omega⟩ - (2 : K) * f ⟨1, by omega⟩ + f ⟨2, by omega⟩)) :=
      mul_nonneg_of (by grind) (sq_nonneg _)
    grind

/-- **Theorem 2.10 (Exact Algebraic Spectral Characterization for L = 4, `lambda_1 = 2 - sqrt(2)`):**
Over any ordered field `K` (zero square roots):
(a) If `λ < 1` and `λ^2 - 4λ + 2 >= 0` (i.e. `λ <= 2 - sqrt(2)`), then
    `λ * pathVarSum 4 f <= pathDirichlet 4 f` for ALL `f : Fin 4 -> K`.
(b) Conversely, if `λ < 1` and `λ^2 - 4λ + 2 < 0` (i.e. `2 - sqrt(2) < λ < 1`),
    the explicit rational witness `f = (1, 1 - λ, -(1 - λ), -1)` strictly violates
    the inequality: `pathDirichlet 4 f < λ * pathVarSum 4 f`. -/
theorem path_poincare_L4_exact_spectral_characterization (lam : K) (hlam1 : lam < 1) :
    (0 ≤ lam * lam - (4 : K) * lam + (2 : K) →
      ∀ f : Fin 4 → K, lam * pathVarSum 4 f ≤ pathDirichlet 4 f) ∧
    (lam * lam - (4 : K) * lam + (2 : K) < 0 →
      ∃ f : Fin 4 → K, pathDirichlet 4 f < lam * pathVarSum 4 f) := by
  have h2pos : (0 : K) < 2 := by
    have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one; grind
  have h4pos : (0 : K) < 4 := by grind
  have h2inv : (2 : K) * (2 : K)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel (by grind)
  have h4inv : (4 : K) * (4 : K)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel (by grind)
  have h2inv_pos : (0 : K) < (2 : K)⁻¹ := inv_pos_of h2pos
  have h4inv_pos : (0 : K) < (4 : K)⁻¹ := inv_pos_of h4pos
  have h1mlam_pos : (0 : K) < 1 - lam := by grind
  have h1mlam_inv : (1 - lam) * (1 - lam)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel (by grind)
  have h1mlam_inv_pos : (0 : K) < (1 - lam)⁻¹ := inv_pos_of h1mlam_pos
  have hdiag : ∀ f : Fin 4 → K,
      let u := f ⟨0, by omega⟩ - f ⟨3, by omega⟩
      let v := f ⟨1, by omega⟩ - f ⟨2, by omega⟩
      let w := f ⟨0, by omega⟩ + f ⟨3, by omega⟩ - f ⟨1, by omega⟩ - f ⟨2, by omega⟩
      pathDirichlet 4 f - lam * pathVarSum 4 f =
        (2 : K)⁻¹ * (1 - lam) * ((u - (1 - lam)⁻¹ * v) * (u - (1 - lam)⁻¹ * v)) +
        (2 : K)⁻¹ * (1 - lam)⁻¹ * (lam * lam - (4 : K) * lam + (2 : K)) * (v * v) +
        (4 : K)⁻¹ * ((2 : K) - lam) * (w * w) := by
    intro f
    unfold pathVarSum pathDirichlet pathMean
    dsimp only
    rw [fsum_four, fsum_four, fsum_three, natToK_four]
    grind
  constructor
  · intro hpoly f
    have hd := hdiag f
    dsimp only at hd
    have t1 : 0 ≤ (2 : K)⁻¹ * (1 - lam) *
        ((f ⟨0, by omega⟩ - f ⟨3, by omega⟩ - (1 - lam)⁻¹ * (f ⟨1, by omega⟩ - f ⟨2, by omega⟩)) *
         (f ⟨0, by omega⟩ - f ⟨3, by omega⟩ - (1 - lam)⁻¹ * (f ⟨1, by omega⟩ - f ⟨2, by omega⟩))) :=
      mul_nonneg_of (mul_nonneg_of (by grind) (by grind)) (sq_nonneg _)
    have t2 : 0 ≤ (2 : K)⁻¹ * (1 - lam)⁻¹ * (lam * lam - (4 : K) * lam + (2 : K)) *
        ((f ⟨1, by omega⟩ - f ⟨2, by omega⟩) * (f ⟨1, by omega⟩ - f ⟨2, by omega⟩)) :=
      mul_nonneg_of (mul_nonneg_of (mul_nonneg_of (by grind) (by grind)) hpoly) (sq_nonneg _)
    have t3 : 0 ≤ (4 : K)⁻¹ * ((2 : K) - lam) *
        ((f ⟨0, by omega⟩ + f ⟨3, by omega⟩ - f ⟨1, by omega⟩ - f ⟨2, by omega⟩) *
         (f ⟨0, by omega⟩ + f ⟨3, by omega⟩ - f ⟨1, by omega⟩ - f ⟨2, by omega⟩)) :=
      mul_nonneg_of (mul_nonneg_of (by grind) (by grind)) (sq_nonneg _)
    grind
  · intro hneg
    let f : Fin 4 → K := fun i =>
      if i.val = 0 then (1 : K)
      else if i.val = 1 then 1 - lam
      else if i.val = 2 then -(1 - lam)
      else -(1 : K)
    refine ⟨f, ?_⟩
    have hf0 : f ⟨0, by omega⟩ = 1 := rfl
    have hf1 : f ⟨1, by omega⟩ = 1 - lam := rfl
    have hf2 : f ⟨2, by omega⟩ = -(1 - lam) := rfl
    have hf3 : f ⟨3, by omega⟩ = -1 := rfl
    have hd := hdiag f
    dsimp only at hd
    rw [hf0, hf1, hf2, hf3] at hd
    have hval : pathDirichlet 4 f - lam * pathVarSum 4 f =
        (2 : K) * (1 - lam) * (lam * lam - (4 : K) * lam + (2 : K)) := by grind
    have hneg_prod : (2 : K) * (1 - lam) * (lam * lam - (4 : K) * lam + (2 : K)) < 0 := by
      have hp : (0 : K) < (2 : K) * (1 - lam) := mul_pos_of h2pos h1mlam_pos
      have hn : (0 : K) < -(lam * lam - (4 : K) * lam + (2 : K)) := by grind
      have hpos := mul_pos_of hp hn
      grind
    grind

private theorem pair_length_sum_edge (L k : Nat) (hk : k + 1 < L) :
    (2 : K) * fsum L (fun a => fsum L (fun b =>
      if a.val ≤ k ∧ k < b.val then natToK (b.val - a.val) else 0)) =
    natToK L * natToK ((k + 1) * (L - 1 - k)) := by
  have hinner : ∀ a : Fin L,
      (2 : K) * fsum L (fun b => if a.val ≤ k ∧ k < b.val then natToK (b.val - a.val) else 0) =
      if a.val ≤ k then natToK ((L - 1 - k) * (L + k - 2 * a.val)) else 0 := by
    intro a
    by_cases hak : a.val ≤ k
    · rw [if_pos_K hak]
      have hsimp : fsum L (fun b => if a.val ≤ k ∧ k < b.val then natToK (K := K) (b.val - a.val) else 0) =
          fsum L (fun b => if k < b.val then natToK (K := K) (b.val - a.val) else 0) :=
        fsum_congr (fun b => by
          by_cases hkb : k < b.val
          · rw [if_pos_K ⟨hak, hkb⟩, if_pos_K hkb]
          · rw [if_neg_K (fun h => hkb h.2), if_neg_K hkb])
      rw [hsimp]
      suffices h : ∀ m : Nat, (hm : m ≤ L) →
          (2 : K) * fsum m (fun b => if k < b.val then natToK (K := K) (b.val - a.val) else 0) =
          if m ≤ k + 1 then (0 : K) else natToK ((m - 1 - k) * (m + k - 2 * a.val)) by
        have hL := h L (Nat.le_refl L)
        rw [if_neg_K (by omega : ¬ (L ≤ k + 1))] at hL
        exact hL
      intro m hm
      induction m with
      | zero => rw [fsum_zero_eq, if_pos_K (Nat.zero_le _)]; grind
      | succ m ih =>
        rw [fsum_succ_eq]
        have hih := ih (Nat.le_of_succ_le hm)
        have hcast :
            (fsum m fun b : Fin m =>
              if k < b.castSucc.val then natToK (K := K) (b.castSucc.val - a.val) else 0) =
            fsum m (fun b : Fin m => if k < b.val then natToK (b.val - a.val) else 0) :=
          fsum_congr (fun _ => rfl)
        rw [hcast]
        dsimp only
        by_cases hmk : m + 1 ≤ k + 1
        · rw [if_pos_K (by omega : m ≤ k + 1)] at hih
          rw [if_pos_K hmk, if_neg_K (by omega : ¬ (k < m))]; grind
        · rw [if_neg_K hmk, if_pos_K (by omega : k < m)]
          by_cases hm1 : m ≤ k + 1
          · have heq : m = k + 1 := by omega
            rw [if_pos_K hm1] at hih
            have h2m : (2 : K) * natToK (m - a.val) = natToK (2 * (m - a.val)) := by
              rw [natToK_mul, natToK_two]
            have hstep : (2 : K) * (fsum m (fun b => if k < b.val then natToK (b.val - a.val) else 0) +
                natToK (m - a.val)) = natToK (2 * (m - a.val)) := by grind
            rw [hstep]; congr 1
            rw [heq]
            have h1 : k + 1 + 1 - 1 - k = 1 := by omega
            have h2 : k + 1 + 1 + k - 2 * a.val = 2 * (k + 1 - a.val) := by omega
            rw [h1, h2, Nat.one_mul]
          · rw [if_neg_K hm1] at hih
            have h2m : (2 : K) * natToK (m - a.val) = natToK (2 * (m - a.val)) := by
              rw [natToK_mul, natToK_two]
            have hstep : (2 : K) * (fsum m (fun b => if k < b.val then natToK (b.val - a.val) else 0) +
                natToK (m - a.val)) =
                natToK ((m - 1 - k) * (m + k - 2 * a.val)) + natToK (2 * (m - a.val)) := by grind
            rw [hstep, ← natToK_add]; congr 1
            have h2 : m + 1 + k - 2 * a.val = (m + k - 2 * a.val) + 1 := by omega
            have h3 : m + 1 - 1 - k = (m - 1 - k) + 1 := by omega
            rw [h2, h3]
            simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
            omega
    · rw [if_neg_K hak]
      have hz : fsum L (fun b => if a.val ≤ k ∧ k < b.val then natToK (K := K) (b.val - a.val) else 0) = 0 := by
        rw [fsum_congr (fun b => if_neg_K (fun h => hak h.1)), fsum_zero]
      rw [hz]; grind
  rw [← fsum_mul_left, fsum_congr hinner]
  suffices houter : ∀ m : Nat, (hm : m ≤ L) →
      fsum m (fun a => if a.val ≤ k then natToK (K := K) ((L - 1 - k) * (L + k - 2 * a.val)) else 0) =
      if m ≤ k + 1 then natToK (K := K) ((L - 1 - k) * (m * (L + k + 1 - m)))
      else natToK (K := K) ((L - 1 - k) * ((k + 1) * L)) by
    have hL := houter L (Nat.le_refl L)
    rw [if_neg_K (by omega : ¬ (L ≤ k + 1))] at hL
    rw [hL, ← natToK_mul]; congr 1
    rw [Nat.mul_comm (k + 1) L, ← Nat.mul_assoc, Nat.mul_comm (L - 1 - k) L,
        Nat.mul_assoc, Nat.mul_comm (L - 1 - k) (k + 1)]
  intro m hm
  induction m with
  | zero => rw [fsum_zero_eq, if_pos_K (Nat.zero_le _)]; simp only [Nat.zero_mul, Nat.mul_zero, natToK_zero]
  | succ m ih =>
    rw [fsum_succ_eq]
    have hih := ih (Nat.le_of_succ_le hm)
    have hcast :
        (fsum m fun a : Fin m =>
          if a.castSucc.val ≤ k then natToK (K := K) ((L - 1 - k) * (L + k - 2 * a.castSucc.val)) else 0) =
        fsum m (fun a : Fin m =>
          if a.val ≤ k then natToK ((L - 1 - k) * (L + k - 2 * a.val)) else 0) :=
      fsum_congr (fun _ => rfl)
    rw [hcast]
    dsimp only
    by_cases hmk : m + 1 ≤ k + 1
    · rw [if_pos_K (by omega : m ≤ k + 1)] at hih
      rw [if_pos_K hmk, if_pos_K (by omega : m ≤ k), hih, ← natToK_add]
      congr 1; rw [← Nat.mul_add]; congr 1
      have h1 : L + k + 1 - (m + 1) = L + k - m := by omega
      have h2 : L + k + 1 - m = (L + k - m) + 1 := by omega
      rw [h1, h2]
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
    · rw [if_neg_K hmk, if_neg_K (by omega : ¬ (m ≤ k))]
      by_cases hm1 : m ≤ k + 1
      · have heq : m = k + 1 := by omega
        rw [if_pos_K hm1] at hih
        rw [hih, heq]
        have hz : L + k + 1 - (k + 1) = L := by omega
        rw [hz]; grind
      · rw [if_neg_K hm1] at hih
        rw [hih]; grind

/-- **Theorem 2.11 (General-L Discrete Path Poincare Inequality with Sharp `L^2 / 8` Constant):**
For EVERY path length `L >= 2` and EVERY `f : Fin L -> K`:
`pathVarSum L f <= (L^2 / 8) * pathDirichlet L f`. -/
theorem path_poincare_general_L_bound {m : Nat} (f : Fin (m + 2) → K) :
    pathVarSum (m + 2) f ≤ (natToK ((m + 2) * (m + 2)) * (8 : K)⁻¹) * pathDirichlet (m + 2) f := by
  let L := m + 2
  have hL : 0 < L := by omega
  have hLpos : (0 : K) < natToK L := natToK_pos L hL
  have h2pos : (0 : K) < 2 := by
    have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one; grind
  have h8pos : (0 : K) < 8 := by grind
  have h8inv : (8 : K) * (8 : K)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel (by grind)
  have h8inv_pos : (0 : K) < (8 : K)⁻¹ := inv_pos_of h8pos
  have h2inv : (2 : K) * (2 : K)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel (by grind)
  have hLinv : natToK (K := K) L * (natToK L)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel (by grind)
  have hLinv_pos : (0 : K) < (natToK L)⁻¹ := inv_pos_of hLpos
  let Δ : Fin (m + 1) → K := fun k =>
    f ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ - f ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
  have htele : ∀ (a b : Fin L), a.val ≤ b.val →
      f b - f a = fsum (m + 1) (fun k => if a.val ≤ k.val ∧ k.val < b.val then Δ k else 0) := by
    intro a b hab
    suffices h : ∀ r : Nat, (hr : r ≤ m + 1) →
        fsum r (fun k => if a.val ≤ k.val ∧ k.val < b.val then Δ ⟨k.val, Nat.lt_of_lt_of_le k.isLt hr⟩ else 0) =
        if r ≤ a.val then 0
        else if r ≤ b.val then f ⟨r, by omega⟩ - f a
        else f b - f a by
      have hfull := h (m + 1) (Nat.le_refl _)
      have heq_f : fsum (m + 1) (fun k => if a.val ≤ k.val ∧ k.val < b.val then
            Δ ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_refl _)⟩ else 0) =
          fsum (m + 1) (fun k => if a.val ≤ k.val ∧ k.val < b.val then Δ k else 0) :=
        fsum_congr (fun k => rfl)
      rw [heq_f] at hfull
      by_cases h1 : m + 1 ≤ a.val
      · have hba : b = a := Fin.ext (by omega)
        rw [if_pos_K h1] at hfull
        rw [hfull, hba]; grind
      · rw [if_neg_K h1] at hfull
        by_cases h2 : m + 1 ≤ b.val
        · have hbe : (⟨m + 1, by omega⟩ : Fin L) = b := Fin.ext (by dsimp; omega)
          rw [if_pos_K h2, hbe] at hfull; exact hfull.symm
        · rw [if_neg_K h2] at hfull; exact hfull.symm
    intro r hr
    induction r with
    | zero => rw [fsum_zero_eq, if_pos_K (Nat.zero_le _)]
    | succ r ih =>
      rw [fsum_succ_eq]
      have hih := ih (Nat.le_of_succ_le hr)
      have hcast :
          (fsum r fun k : Fin r =>
            if a.val ≤ k.castSucc.val ∧ k.castSucc.val < b.val then
              Δ ⟨k.castSucc.val, Nat.lt_of_lt_of_le k.castSucc.isLt hr⟩ else 0) =
          fsum r (fun k : Fin r =>
            if a.val ≤ k.val ∧ k.val < b.val then
              Δ ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_of_succ_le hr)⟩ else 0) :=
        fsum_congr (fun _ => rfl)
      rw [hcast, hih]
      dsimp only
      by_cases h1 : r + 1 ≤ a.val
      · rw [if_pos_K (by omega : r ≤ a.val), if_pos_K h1, if_neg_K (by omega : ¬ (a.val ≤ r ∧ r < b.val))]; grind
      · rw [if_neg_K h1]
        by_cases h2 : r + 1 ≤ b.val
        · rw [if_pos_K h2, if_pos_K (by omega : a.val ≤ r ∧ r < b.val)]
          by_cases hra : r ≤ a.val
          · rw [if_pos_K hra]; unfold Δ
            have hae : (⟨r, by omega⟩ : Fin L) = a := Fin.ext (by dsimp; omega)
            rw [hae]; grind
          · rw [if_neg_K hra, if_pos_K (by omega : r ≤ b.val)]; unfold Δ; grind
        · rw [if_neg_K h2, if_neg_K (by omega : ¬ (a.val ≤ r ∧ r < b.val))]
          by_cases hra : r ≤ a.val
          · have hbe : b = a := Fin.ext (by omega)
            rw [if_pos_K hra, hbe]; grind
          · by_cases hrb' : r ≤ b.val
            · have hbe : (⟨r, by omega⟩ : Fin L) = b := Fin.ext (by dsimp; omega)
              rw [if_neg_K hra, if_pos_K hrb', hbe]; grind
            · rw [if_neg_K hra, if_neg_K hrb']; grind
  have hpair_cs : ∀ (a b : Fin L), a.val ≤ b.val →
      (f b - f a) * (f b - f a) ≤
      natToK (b.val - a.val) * fsum (m + 1) (fun k => if a.val ≤ k.val ∧ k.val < b.val then Δ k * Δ k else 0) := by
    intro a b hab
    rw [htele a b hab]
    let ind : Fin (m + 1) → K := fun k => if a.val ≤ k.val ∧ k.val < b.val then 1 else 0
    let val : Fin (m + 1) → K := fun k => if a.val ≤ k.val ∧ k.val < b.val then Δ k else 0
    have hprod_eq : fsum (m + 1) (fun k => if a.val ≤ k.val ∧ k.val < b.val then Δ k else 0) =
        fsum (m + 1) (fun k => ind k * val k) := by
      apply fsum_congr; intro k; dsimp only [ind, val]
      by_cases hc : a.val ≤ k.val ∧ k.val < b.val
      · rw [if_pos_K hc]; grind
      · rw [if_neg_K hc]; grind
    rw [hprod_eq]
    have hcs := fsum_cauchy_schwarz (m + 1) ind val
    have hind_sq : fsum (m + 1) (fun k => ind k * ind k) = natToK (b.val - a.val) := by
      have hsq : ∀ k : Fin (m + 1), ind k * ind k = if a.val ≤ k.val ∧ k.val < b.val then 1 else 0 := by
        intro k; dsimp only [ind]
        by_cases hc : a.val ≤ k.val ∧ k.val < b.val
        · rw [if_pos_K hc]; grind
        · rw [if_neg_K hc]; grind
      rw [fsum_congr hsq]
      suffices hcnt : ∀ r : Nat, (hr : r ≤ m + 1) →
          fsum r (fun k => if a.val ≤ k.val ∧ k.val < b.val then (1 : K) else 0) =
          if r ≤ a.val then 0 else if r ≤ b.val then natToK (r - a.val) else natToK (b.val - a.val) by
        have hfull := hcnt (m + 1) (Nat.le_refl _)
        by_cases h1 : m + 1 ≤ a.val
        · have heq : b.val - a.val = 0 := by omega
          rw [if_pos_K h1] at hfull; rw [hfull, heq, natToK_zero]
        · rw [if_neg_K h1] at hfull
          by_cases h2 : m + 1 ≤ b.val
          · have heq : m + 1 = b.val := by omega
            rw [if_pos_K h2] at hfull; rw [hfull, heq]
          · rw [if_neg_K h2] at hfull; exact hfull
      intro r hr
      induction r with
      | zero => rw [fsum_zero_eq, if_pos_K (Nat.zero_le _)]
      | succ r ih =>
        rw [fsum_succ_eq]
        have hih := ih (Nat.le_of_succ_le hr)
        have hcast :
            (fsum r fun k : Fin r => if a.val ≤ k.castSucc.val ∧ k.castSucc.val < b.val then (1 : K) else 0) =
            fsum r (fun k : Fin r => if a.val ≤ k.val ∧ k.val < b.val then (1 : K) else 0) :=
          fsum_congr (fun _ => rfl)
        rw [hcast, hih]
        dsimp only
        by_cases h1 : r + 1 ≤ a.val
        · rw [if_pos_K (by omega : r ≤ a.val), if_pos_K h1, if_neg_K (by omega : ¬ (a.val ≤ r ∧ r < b.val))]; grind
        · rw [if_neg_K h1]
          by_cases h2 : r + 1 ≤ b.val
          · rw [if_pos_K h2, if_pos_K (by omega : a.val ≤ r ∧ r < b.val)]
            by_cases hra : r ≤ a.val
            · rw [if_pos_K hra]
              have hsub : r + 1 - a.val = 1 := by omega
              rw [hsub, natToK_one]; grind
            · rw [if_neg_K hra, if_pos_K (by omega : r ≤ b.val)]
              have hsub : r + 1 - a.val = (r - a.val) + 1 := by omega
              rw [hsub, natToK_succ]
          · rw [if_neg_K h2, if_neg_K (by omega : ¬ (a.val ≤ r ∧ r < b.val))]
            by_cases hra : r ≤ a.val
            · have heq : b.val - a.val = 0 := by omega
              rw [if_pos_K hra, heq, natToK_zero]; grind
            · by_cases hrb' : r ≤ b.val
              · have heq : r = b.val := by omega
                rw [if_neg_K hra, if_pos_K hrb', heq]; grind
              · rw [if_neg_K hra, if_neg_K hrb']; grind
    have hval_sq : fsum (m + 1) (fun k => val k * val k) =
        fsum (m + 1) (fun k => if a.val ≤ k.val ∧ k.val < b.val then Δ k * Δ k else 0) := by
      apply fsum_congr; intro k; dsimp only [val]
      by_cases hc : a.val ≤ k.val ∧ k.val < b.val
      · rw [if_pos_K hc, if_pos_K hc]
      · rw [if_neg_K hc, if_neg_K hc]; grind
    rw [hind_sq, hval_sq] at hcs
    exact hcs
  have hsym :
      fsum L (fun a => fsum L (fun b => (f a - f b) * (f a - f b))) =
      (2 : K) * fsum L (fun a => fsum L (fun b => if a.val < b.val then (f b - f a) * (f b - f a) else 0)) := by
    have hsplit : ∀ a b : Fin L,
        (f a - f b) * (f a - f b) =
        (if a.val < b.val then (f b - f a) * (f b - f a) else 0) +
        (if b.val < a.val then (f a - f b) * (f a - f b) else 0) := by
      intro a b
      by_cases h1 : a.val < b.val
      · rw [if_pos_K h1, if_neg_K (by omega : ¬ (b.val < a.val))]; grind
      · by_cases h2 : b.val < a.val
        · rw [if_neg_K h1, if_pos_K h2]; grind
        · have heq : a = b := Fin.ext (by omega)
          rw [if_neg_K h1, if_neg_K h2, heq]; grind
    have hr : ∀ a : Fin L,
        fsum L (fun b => (f a - f b) * (f a - f b)) =
        fsum L (fun b => if a.val < b.val then (f b - f a) * (f b - f a) else 0) +
        fsum L (fun b => if b.val < a.val then (f a - f b) * (f a - f b) else 0) := by
      intro a; rw [fsum_congr (hsplit a), fsum_add]
    rw [fsum_congr hr, fsum_add, fsum_swap L L (fun a b => if b.val < a.val then (f a - f b) * (f a - f b) else 0)]
    grind
  have hupper :
      fsum L (fun a => fsum L (fun b => if a.val < b.val then (f b - f a) * (f b - f a) else 0)) ≤
      fsum (m + 1) (fun k =>
        fsum L (fun a => fsum L (fun b => if a.val ≤ k.val ∧ k.val < b.val then natToK (b.val - a.val) else 0)) *
        (Δ k * Δ k)) := by
    have hstep1 :
        fsum L (fun a => fsum L (fun b => if a.val < b.val then (f b - f a) * (f b - f a) else 0)) ≤
        fsum L (fun a => fsum L (fun b =>
          fsum (m + 1) (fun k =>
            if a.val ≤ k.val ∧ k.val < b.val then natToK (b.val - a.val) * (Δ k * Δ k) else 0))) := by
      apply fsum_le_fsum; intro a
      apply fsum_le_fsum; intro b
      by_cases hab : a.val < b.val
      · rw [if_pos_K hab]
        have hcs := hpair_cs a b (Nat.le_of_lt hab)
        have hpull : natToK (b.val - a.val) *
            fsum (m + 1) (fun k => if a.val ≤ k.val ∧ k.val < b.val then Δ k * Δ k else 0) =
            fsum (m + 1) (fun k => if a.val ≤ k.val ∧ k.val < b.val then natToK (b.val - a.val) * (Δ k * Δ k) else 0) := by
          rw [← fsum_mul_left]
          apply fsum_congr; intro k
          by_cases hc : a.val ≤ k.val ∧ k.val < b.val
          · rw [if_pos_K hc, if_pos_K hc]
          · rw [if_neg_K hc, if_neg_K hc]; grind
        rw [← hpull]; exact hcs
      · rw [if_neg_K hab]
        apply fsum_nonneg; intro k
        rw [if_neg_K (fun hc => hab (Nat.lt_of_le_of_lt hc.1 hc.2))]
        exact le_refl_K 0
    have hswap :
        fsum L (fun a => fsum L (fun b =>
          fsum (m + 1) (fun k =>
            if a.val ≤ k.val ∧ k.val < b.val then natToK (b.val - a.val) * (Δ k * Δ k) else 0))) =
        fsum (m + 1) (fun k =>
          fsum L (fun a => fsum L (fun b => if a.val ≤ k.val ∧ k.val < b.val then natToK (b.val - a.val) else 0)) *
          (Δ k * Δ k)) := by
      have hs1 : ∀ a : Fin L,
          fsum L (fun b => fsum (m + 1) (fun k =>
            if a.val ≤ k.val ∧ k.val < b.val then natToK (b.val - a.val) * (Δ k * Δ k) else 0)) =
          fsum (m + 1) (fun k => fsum L (fun b =>
            if a.val ≤ k.val ∧ k.val < b.val then natToK (b.val - a.val) * (Δ k * Δ k) else 0)) :=
        fun a => fsum_swap L (m + 1) _
      rw [fsum_congr hs1, fsum_swap L (m + 1)]
      apply fsum_congr; intro k
      rw [← fsum_mul_right]
      apply fsum_congr; intro a
      rw [← fsum_mul_right]
      apply fsum_congr; intro b
      by_cases hc : a.val ≤ k.val ∧ k.val < b.val
      · rw [if_pos_K hc, if_pos_K hc]
      · rw [if_neg_K hc, if_neg_K hc]; grind
    rw [← hswap]; exact hstep1
  have hweight_bound :
      fsum (m + 1) (fun k =>
        fsum L (fun a => fsum L (fun b => if a.val ≤ k.val ∧ k.val < b.val then natToK (b.val - a.val) else 0)) *
        (Δ k * Δ k)) ≤
      (natToK L * natToK (L * L) * (8 : K)⁻¹) * pathDirichlet L f := by
    have hdir : pathDirichlet L f = fsum (m + 1) (fun k => Δ k * Δ k) := rfl
    rw [hdir, ← fsum_mul_left]
    apply fsum_le_fsum; intro k
    have hedge := pair_length_sum_edge (K := K) L k.val (Nat.succ_lt_succ k.isLt)
    have hamgm : 4 * ((k.val + 1) * (L - 1 - k.val)) ≤ L * L := by
      have hsum : (k.val + 1) + (L - 1 - k.val) = L := by omega
      have hsq : L * L = ((k.val + 1) + (L - 1 - k.val)) * ((k.val + 1) + (L - 1 - k.val)) := by rw [hsum]
      rw [hsq]
      generalize ha : k.val + 1 = a
      generalize hb : L - 1 - k.val = b
      by_cases hcmp : a ≤ b
      · have hd : b = a + (b - a) := by omega
        generalize b - a = d at hd
        rw [hd]; simp only [Nat.mul_add, Nat.add_mul]
        have hcomm : d * a = a * d := Nat.mul_comm d a
        rw [hcomm]; omega
      · have hd : a = b + (a - b) := by omega
        generalize a - b = d at hd
        rw [hd]; simp only [Nat.mul_add, Nat.add_mul]
        have hcomm : d * b = b * d := Nat.mul_comm d b
        rw [hcomm]; omega
    have hcoeff :
        fsum L (fun a => fsum L (fun b => if a.val ≤ k.val ∧ k.val < b.val then natToK (b.val - a.val) else 0)) ≤
        natToK L * natToK (L * L) * (8 : K)⁻¹ := by
      have h4eq : (4 : K) * natToK ((k.val + 1) * (L - 1 - k.val)) =
          natToK (4 * ((k.val + 1) * (L - 1 - k.val))) := by
        rw [natToK_mul 4, natToK_four]
      have hm : (4 : K) * natToK ((k.val + 1) * (L - 1 - k.val)) ≤ natToK (L * L) := by
        rw [h4eq]; exact natToK_mono hamgm
      have hmulL := mul_le_mul_of_nonneg_left hm (natToK_nonneg L)
      have h8le : (8 : K) * fsum L (fun a => fsum L (fun b =>
          if a.val ≤ k.val ∧ k.val < b.val then natToK (b.val - a.val) else 0)) ≤
          natToK L * natToK (L * L) := by grind
      have hfin := mul_le_mul_of_nonneg_right h8le (by grind : (0 : K) ≤ (8 : K)⁻¹)
      grind
    exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg (Δ k))
  have hlag := lagrange_variance_pairwise_identity hL f
  have hcomb : natToK L * pathVarSum L f ≤ natToK L * ((natToK (L * L) * (8 : K)⁻¹) * pathDirichlet L f) := by
    grind
  have hfin := mul_le_mul_of_nonneg_left hcomb (by grind : (0 : K) ≤ (natToK L)⁻¹)
  grind

/-! ### Exact Cartesian-Product Poincare Tensorization & Dimension-Independent Cube Poincare -/

/-- Exact discrete `L^2` variance sum on `Q_{L,d}`. -/
def cubeVarSum (d L : Nat) (A : (Fin d → Fin L) → K) : K :=
  cubeSum d L (fun x => (A x - cubeMean d L A) * (A x - cubeMean d L A))

/-- Exact discrete `L^2` Dirichlet energy on `Q_{L,d}` (sum of squared nearest-neighbor
differences over all `d` coordinate directions). -/
def cubeDirichlet : (d L : Nat) → ((Fin d → Fin L) → K) → K
  | 0, _, _ => 0
  | d + 1, L, A =>
      fsum L (fun c => cubeDirichlet d L (fun x => A (snocCoord x c))) +
      cubeSum d L (fun x => pathDirichlet L (fun c => A (snocCoord x c)))

theorem cubeDirichlet_zero_eq (L : Nat) (A : (Fin 0 → Fin L) → K) :
    cubeDirichlet 0 L A = 0 := rfl

theorem cubeDirichlet_succ_eq (d L : Nat) (A : (Fin (d + 1) → Fin L) → K) :
    cubeDirichlet (d + 1) L A =
      fsum L (fun c => cubeDirichlet d L (fun x => A (snocCoord x c))) +
      cubeSum d L (fun x => pathDirichlet L (fun c => A (snocCoord x c))) := rfl

/-- **Theorem 2.12 (Exact Cartesian-Product Poincare Tensorization Theorem):**
If the `d`-cube and the 1D path `P_L` both satisfy discrete Poincare inequalities
with constant `C >= 0`, then the `(d+1)`-cube satisfies the exact Poincare inequality
with the SAME constant `C`. -/
theorem cartesian_product_poincare_tensorization {d L : Nat} (hL : 0 < L) (C : K) (hC : 0 ≤ C)
    (hSlice : ∀ B : (Fin d → Fin L) → K, cubeVarSum d L B ≤ C * cubeDirichlet d L B)
    (hPath : ∀ g : Fin L → K, pathVarSum L g ≤ C * pathDirichlet L g)
    (A : (Fin (d + 1) → Fin L) → K) :
    cubeVarSum (d + 1) L A ≤ C * cubeDirichlet (d + 1) L A := by
  let g : Fin L → K := fun c => cubeMean d L (fun x => A (snocCoord x c))
  let μ : K := pathMean L g
  have hμ : cubeMean (d + 1) L A = μ := cubeMean_succ_eq hL A
  have hLTV : cubeVarSum (d + 1) L A =
      fsum L (fun c => cubeVarSum d L (fun x => A (snocCoord x c))) +
      powK (natToK L) d * pathVarSum L g := by
    unfold cubeVarSum
    rw [hμ, cubeSum_succ_eq]
    have hper_c : ∀ c : Fin L,
        cubeSum d L (fun x => (A (snocCoord x c) - μ) * (A (snocCoord x c) - μ)) =
        cubeVarSum d L (fun x => A (snocCoord x c)) +
        powK (natToK L) d * ((g c - μ) * (g c - μ)) := by
      intro c
      unfold cubeVarSum
      have hzero_cross :
          cubeSum d L (fun x => A (snocCoord x c) - g c) = 0 := by
        have hPpos : (0 : K) < powK (natToK L) d := powK_pos (natToK_pos L hL) d
        have hPinv : powK (natToK (K := K) L) d * (powK (natToK L) d)⁻¹ = 1 :=
          Lean.Grind.Field.mul_inv_cancel (by grind)
        have hsub : cubeSum d L (fun x => A (snocCoord x c) - g c) =
            cubeSum d L (fun x => A (snocCoord x c)) - powK (natToK L) d * g c := by
          have : (fun x => A (snocCoord x c) - g c) =
              (fun x => A (snocCoord x c) + (-g c)) := by funext x; grind
          rw [this, cubeSum_add, cubeSum_const]; grind
        rw [hsub]; unfold g cubeMean; grind
      have hexp : ∀ x : Fin d → Fin L,
          (A (snocCoord x c) - μ) * (A (snocCoord x c) - μ) =
          (A (snocCoord x c) - g c) * (A (snocCoord x c) - g c) +
          ((2 : K) * (g c - μ)) * (A (snocCoord x c) - g c) +
          (g c - μ) * (g c - μ) := by intro x; grind
      have hrew : (fun x : Fin d → Fin L => (A (snocCoord x c) - μ) * (A (snocCoord x c) - μ)) =
          (fun x => ((A (snocCoord x c) - g c) * (A (snocCoord x c) - g c) +
            ((2 : K) * (g c - μ)) * (A (snocCoord x c) - g c)) + (g c - μ) * (g c - μ)) :=
        funext hexp
      rw [hrew, cubeSum_add, cubeSum_add, cubeSum_mul_left, hzero_cross, cubeSum_const]
      grind
    rw [fsum_congr hper_c, fsum_add, fsum_mul_left]
    rfl
  have hCS_dir :
      powK (natToK L) d * pathDirichlet L g ≤
      cubeSum d L (fun x => pathDirichlet L (fun c => A (snocCoord x c))) := by
    have hcs_cube : ∀ (d0 : Nat) (B : (Fin d0 → Fin L) → K),
        cubeSum d0 L B * cubeSum d0 L B ≤ powK (natToK L) d0 * cubeSum d0 L (fun x => B x * B x) := by
      intro d0
      induction d0 with
      | zero =>
        intro B
        rw [cubeSum_zero_eq, cubeSum_zero_eq, powK_zero]
        generalize B (fun μ => nomatch μ) = v
        grind
      | succ d' ih' =>
        intro B
        rw [cubeSum_succ_eq, cubeSum_succ_eq, powK_succ]
        have h1 := fsum_cauchy_schwarz L (fun _ => (1 : K))
          (fun c => cubeSum d' L (fun x => B (snocCoord x c)))
        have hones : fsum L (fun _ => (1 : K) * (1 : K)) = natToK L := by
          have : (fun _ : Fin L => (1 : K) * (1 : K)) = (fun _ => (1 : K)) := by funext _; grind
          rw [this, fsum_const]; grind
        have hprod1 : fsum L (fun c => (1 : K) * cubeSum d' L (fun x => B (snocCoord x c))) =
            fsum L (fun c => cubeSum d' L (fun x => B (snocCoord x c))) :=
          fsum_congr (fun _ => by grind)
        rw [hones, hprod1] at h1
        have h2 : fsum L (fun c => cubeSum d' L (fun x => B (snocCoord x c)) *
            cubeSum d' L (fun x => B (snocCoord x c))) ≤
            powK (natToK L) d' * fsum L (fun c => cubeSum d' L (fun x => B (snocCoord x c) * B (snocCoord x c))) := by
          rw [← fsum_mul_left]
          exact fsum_le_fsum (fun c => ih' (fun x => B (snocCoord x c)))
        have h3 := mul_le_mul_of_nonneg_left h2 (natToK_nonneg L)
        grind
    cases L with
    | zero => exact absurd hL (Nat.lt_irrefl 0)
    | succ m =>
      unfold pathDirichlet
      have hPpos : (0 : K) < powK (natToK (m + 1)) d := powK_pos (natToK_pos (m + 1) hL) d
      have hPinv : powK (natToK (K := K) (m + 1)) d * (powK (natToK (m + 1)) d)⁻¹ = 1 :=
        Lean.Grind.Field.mul_inv_cancel (by grind)
      have hPinv_pos : (0 : K) < (powK (natToK (m + 1)) d)⁻¹ := inv_pos_of hPpos
      have hswap_cube : ∀ (k : Nat) (F : (Fin d → Fin (m + 1)) → Fin k → K),
          cubeSum d (m + 1) (fun x => fsum k (fun i => F x i)) =
          fsum k (fun i => cubeSum d (m + 1) (fun x => F x i)) := by
        intro k F
        induction k with
        | zero =>
          have h0 : (fun x => fsum 0 (fun i => F x i)) = (fun _ => (0 : K)) := rfl
          rw [h0, cubeSum_const, fsum_zero_eq]; grind
        | succ k ihk =>
          have hpt : (fun x => fsum (k + 1) (fun i => F x i)) =
              (fun x => fsum k (fun i => F x i.castSucc) + F x ⟨k, Nat.lt_succ_self k⟩) := rfl
          rw [hpt, cubeSum_add, ihk (fun x i => F x i.castSucc), fsum_succ_eq]
      rw [hswap_cube m, ← fsum_mul_left]
      apply fsum_le_fsum; intro i
      let D : (Fin d → Fin (m + 1)) → K := fun x =>
        A (snocCoord x ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) -
        A (snocCoord x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      have hdiff_g : g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ - g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ =
          (powK (natToK (m + 1)) d)⁻¹ * cubeSum d (m + 1) D := by
        unfold g cubeMean D
        have hneg : cubeSum d (m + 1) (fun x => -A (snocCoord x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) =
            -cubeSum d (m + 1) (fun x => A (snocCoord x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) := by
          have : (fun x => -A (snocCoord x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) =
              (fun x => (-1 : K) * A (snocCoord x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) := by
            funext x; grind
          rw [this, cubeSum_mul_left]; grind
        have hsub : cubeSum d (m + 1) (fun x =>
            A (snocCoord x ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) -
            A (snocCoord x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) =
            cubeSum d (m + 1) (fun x => A (snocCoord x ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) -
            cubeSum d (m + 1) (fun x => A (snocCoord x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) := by
          have : (fun x => A (snocCoord x ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) -
              A (snocCoord x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) =
              (fun x => A (snocCoord x ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) +
                (-A (snocCoord x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))) := by funext x; grind
          rw [this, cubeSum_add, hneg]; grind
        rw [hsub]; grind
      rw [hdiff_g]
      have hcsD := hcs_cube d D
      have hmul := mul_le_mul_of_nonneg_left hcsD (by grind : (0 : K) ≤ (powK (natToK (m + 1)) d)⁻¹)
      grind
  rw [hLTV, cubeDirichlet_succ_eq]
  have h1 : fsum L (fun c => cubeVarSum d L (fun x => A (snocCoord x c))) ≤
      C * fsum L (fun c => cubeDirichlet d L (fun x => A (snocCoord x c))) := by
    rw [← fsum_mul_left]
    exact fsum_le_fsum (fun c => hSlice (fun x => A (snocCoord x c)))
  have h2 : powK (natToK L) d * pathVarSum L g ≤
      C * cubeSum d L (fun x => pathDirichlet L (fun c => A (snocCoord x c))) := by
    have hPpos : (0 : K) < powK (natToK L) d := powK_pos (natToK_pos L hL) d
    have hp := mul_le_mul_of_nonneg_left (hPath g) (by grind : (0 : K) ≤ powK (natToK L) d)
    have hc := mul_le_mul_of_nonneg_left hCS_dir hC
    grind
  grind

/-- **Theorem 2.13 (Dimension-Independent Discrete Cube Poincare Inequality):**
If the 1D path `P_L` satisfies `pathVarSum L g <= C * pathDirichlet L g` for all `g`,
then for EVERY dimension `d >= 0` and EVERY field `A : Q_{L,d} -> K`,
`cubeVarSum d L A <= C * cubeDirichlet d L A` with the EXACT SAME dimension-independent
constant `C`. -/
theorem cube_poincare_dimension_independent (d : Nat) {L : Nat} (hL : 0 < L)
    (C : K) (hC : 0 ≤ C)
    (hPath : ∀ g : Fin L → K, pathVarSum L g ≤ C * pathDirichlet L g)
    (A : (Fin d → Fin L) → K) :
    cubeVarSum d L A ≤ C * cubeDirichlet d L A := by
  induction d with
  | zero =>
    unfold cubeVarSum cubeMean
    rw [cubeSum_zero_eq, cubeSum_zero_eq, cubeDirichlet_zero_eq, powK_zero]
    have h1inv : (1 : K)⁻¹ = 1 := by
      have h1 : (1 : K) * (1 : K)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel (by
        have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one; grind)
      grind
    rw [h1inv]
    generalize A (fun μ => nomatch μ) = v
    grind
  | succ d ih =>
    exact cartesian_product_poincare_tensorization hL C hC ih hPath A

/-- **Theorem 2.14 (Analytic Supremum-to-Oscillation Factor-2 Bridge & Exact Saturation):**
For any observable bounded in magnitude by `M >= 0`, `|F(U) - F(U')| <= 2 M`, and
this factor-2 constant is sharp (attained on `F(true) = M, F(false) = -M`). -/
theorem analytic_sup_to_oscillation_factor_two [DecidableLE K] (M : K) (hM : 0 ≤ M) :
    (∀ a b : K, absK a ≤ M → absK b ≤ M → absK (a - b) ≤ (2 : K) * M) ∧
    (∃ F : Bool → K, (∀ b, absK (F b) ≤ M) ∧ absK (F true - F false) = (2 : K) * M) := by
  constructor
  · intro a b ha hb
    have hsub : a - b = a + (-b) := by grind
    rw [hsub]
    have htri := absK_add_le a (-b)
    rw [absK_neg] at htri
    grind
  · refine ⟨fun b => if b then M else -M, ?_, ?_⟩
    · intro b; cases b
      · simp; rw [absK_neg, absK_of_nonneg hM]; exact le_refl_K M
      · simp; rw [absK_of_nonneg hM]; exact le_refl_K M
    · simp
      have h2 : M - -M = (2 : K) * M := by grind
      rw [h2, absK_of_nonneg (by grind)]

end DiscretePoincare

end BalabanDimockStructure
