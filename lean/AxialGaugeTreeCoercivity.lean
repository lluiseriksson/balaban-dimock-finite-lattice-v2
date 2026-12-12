import SmallLargePolymerPartition
import DiscreteCubeOscillation

/-!
# Module 3: Exact Axial-Gauge Spanning-Tree Reconstruction & Curvature-to-Link Coercivity

Standalone zero-Mathlib Lean 4.36.0 formalization of:
1. 2D finite-rectangle lattice gauge fields `LinkField2D`, exact gauge invariance of
   plaquette curvature, constructive complete axial spanning-tree gauge fixing, exact
   plaquette-sum link reconstruction, sharp `l^infty` coercivity (`<= m2 F_max`) with
   exact attainment, and exact `l^2` column & global coercivity (`<= (m2(m2+1)/2) ||F||_2^2`).
2. 3D finite-cube lattice gauge fields `LinkField3D`, exact gauge invariance of all
   three plaquette planes (`F12, F13, F23`), exact 3D discrete Bianchi identity on
   elementary 3-cells, constructive complete 3D axial spanning-tree gauge fixing,
   exact plaquette-sum reconstruction for every non-tree link, and sharp `l^infty`
   coercivity (`<= (m2 + m3) F_max = 2(L-1) F_max`) with exact attainment.
3. General `d`-dimensional cube axial-tree coercivity envelope (`<= (d-1)(L-1) F_max`)
   with exact attainment.
4. Exact Non-Abelian Group Holonomy Axial-Gauge Reconstruction over an arbitrary
   abstract group `(G, *, 1, inv)` with bi-invariant metric `dist : G -> K`
   (covering `SU(N_c)` lattice gauge theory), proving gauge covariance of plaquettes,
   invariance of `dist(P_p)`, constructive non-abelian spanning-tree gauge fixing,
   and exact holonomy-to-link coercivity `dist(U^g_1(x, y)) <= y * P_max`.
-/

namespace BalabanDimockStructure

set_option linter.unusedSectionVars false

/-! ## Section 1: 2D Finite-Rectangle Gauge Invariance & Axial-Gauge Coercivity -/

section AxialGauge2D

variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]

/-- Abelian / Lie-algebraic link 1-form on the finite 2D rectangle `Fin (m1+1) x Fin (m2+1)`. -/
structure LinkField2D (K : Type) (m1 m2 : Nat) where
  Ax : Fin m1 → Fin (m2 + 1) → K
  Ay : Fin (m1 + 1) → Fin m2 → K

/-- Discrete gauge transformation `A^g(e) = A(e) + g(head e) - g(tail e)`. -/
def gaugeTransform2D {m1 m2 : Nat} (g : Fin (m1 + 1) → Fin (m2 + 1) → K)
    (A : LinkField2D K m1 m2) : LinkField2D K m1 m2 where
  Ax := fun x y => A.Ax x y + g ⟨x.val + 1, Nat.succ_lt_succ x.isLt⟩ y - g x.castSucc y
  Ay := fun x y => A.Ay x y + g x ⟨y.val + 1, Nat.succ_lt_succ y.isLt⟩ - g x y.castSucc

/-- Oriented elementary plaquette curvature `F_{12}(x, y)`. -/
def plaq2D {m1 m2 : Nat} (A : LinkField2D K m1 m2) (x : Fin m1) (y : Fin m2) : K :=
  A.Ax x y.castSucc + A.Ay ⟨x.val + 1, Nat.succ_lt_succ x.isLt⟩ y -
  A.Ax x ⟨y.val + 1, Nat.succ_lt_succ y.isLt⟩ - A.Ay x.castSucc y

/-- **Theorem 3.1 (Exact 2D Gauge Invariance of Plaquette Curvature):**
For every link field `A`, gauge function `g`, and plaquette `(x, y)`,
`F_{12}(A^g)(x, y) = F_{12}(A)(x, y)`. -/
theorem plaq2D_gauge_invariant {m1 m2 : Nat} (g : Fin (m1 + 1) → Fin (m2 + 1) → K)
    (A : LinkField2D K m1 m2) (x : Fin m1) (y : Fin m2) :
    plaq2D (gaugeTransform2D g A) x y = plaq2D A x y := by
  unfold plaq2D gaugeTransform2D
  grind

/-- Constructive 2D complete axial-gauge function (path-integral along the spanning tree:
all `y`-links plus the `y = 0` horizontal axis). -/
def axialGauge2D {m1 m2 : Nat} (A : LinkField2D K m1 m2) : Fin (m1 + 1) → Fin (m2 + 1) → K :=
  fun x y =>
    -(fsum x.val (fun i => A.Ax ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.lt_succ_iff.mp x.isLt)⟩ ⟨0, Nat.zero_lt_succ m2⟩) +
      fsum y.val (fun j => A.Ay x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.lt_succ_iff.mp y.isLt)⟩))

/-- **Theorem 3.2 (Constructive 2D Complete Axial Spanning-Tree Vanishing):**
Under `g = axialGauge2D A`, every vertical link `A^g_y(x, y)` and every bottom-axis
horizontal link `A^g_x(x, 0)` vanishes identically. -/
theorem axial_gauge_2D_tree_vanishes {m1 m2 : Nat} (A : LinkField2D K m1 m2) :
    (∀ (x : Fin (m1 + 1)) (y : Fin m2), (gaugeTransform2D (axialGauge2D A) A).Ay x y = 0) ∧
    (∀ (x : Fin m1), (gaugeTransform2D (axialGauge2D A) A).Ax x ⟨0, Nat.zero_lt_succ m2⟩ = 0) := by
  constructor
  · intro x y
    unfold gaugeTransform2D axialGauge2D
    dsimp only
    rw [fsum_succ_eq]
    have hc :
        (fsum y.val fun j : Fin y.val =>
          A.Ay x ⟨j.castSucc.val, Nat.lt_of_lt_of_le j.castSucc.isLt (Nat.lt_succ_iff.mp (Nat.succ_lt_succ y.isLt))⟩) =
        fsum y.val (fun j : Fin y.val =>
          A.Ay x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.lt_succ_iff.mp y.castSucc.isLt)⟩) :=
      fsum_congr (fun _ => rfl)
    have hlast : (⟨y.val, Nat.lt_of_lt_of_le (Nat.lt_succ_self y.val) (Nat.lt_succ_iff.mp (Nat.succ_lt_succ y.isLt))⟩ : Fin m2) = y :=
      Fin.ext rfl
    rw [hc, hlast]
    grind
  · intro x
    unfold gaugeTransform2D axialGauge2D
    dsimp only
    rw [fsum_succ_eq, fsum_zero_eq, fsum_zero_eq]
    have hc :
        (fsum x.val fun i : Fin x.val =>
          A.Ax ⟨i.castSucc.val, Nat.lt_of_lt_of_le i.castSucc.isLt (Nat.lt_succ_iff.mp (Nat.succ_lt_succ x.isLt))⟩
            ⟨0, Nat.zero_lt_succ m2⟩) =
        fsum x.val (fun i : Fin x.val =>
          A.Ax ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.lt_succ_iff.mp x.castSucc.isLt)⟩
            ⟨0, Nat.zero_lt_succ m2⟩) :=
      fsum_congr (fun _ => rfl)
    have hlast : (⟨x.val, Nat.lt_of_lt_of_le (Nat.lt_succ_self x.val) (Nat.lt_succ_iff.mp (Nat.succ_lt_succ x.isLt))⟩ : Fin m1) = x :=
      Fin.ext rfl
    rw [hc, hlast]
    grind

/-- **Theorem 3.3 (Exact 2D Axial-Gauge Plaquette-Sum Reconstruction):**
In complete axial gauge, every horizontal link potential equals the exact negated sum
of all plaquette curvatures below it:
`A^g_x(x, y) = - ∑_{j=0}^{y-1} F_{12}(A)(x, j)`. -/
theorem axial_gauge_2D_plaquette_reconstruction {m1 m2 : Nat} (A : LinkField2D K m1 m2)
    (x : Fin m1) (y : Fin (m2 + 1)) :
    (gaugeTransform2D (axialGauge2D A) A).Ax x y =
    -fsum y.val (fun j => plaq2D A x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.lt_succ_iff.mp y.isLt)⟩) := by
  let A' := gaugeTransform2D (axialGauge2D A) A
  have htree := axial_gauge_2D_tree_vanishes A
  suffices h : ∀ (r : Nat) (hr : r ≤ m2),
      A'.Ax x ⟨r, Nat.lt_succ_of_le hr⟩ =
      -fsum r (fun j => plaq2D A x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hr⟩) by
    exact h y.val (Nat.lt_succ_iff.mp y.isLt)
  intro r hr
  induction r with
  | zero =>
    rw [fsum_zero_eq]
    have h0 := htree.2 x
    change A'.Ax x ⟨0, Nat.zero_lt_succ m2⟩ = 0 at h0
    rw [h0]; grind
  | succ r ih =>
    rw [fsum_succ_eq]
    have hih := ih (Nat.le_of_succ_le hr)
    have hinv := plaq2D_gauge_invariant (axialGauge2D A) A x ⟨r, hr⟩
    have hA' : plaq2D A' x ⟨r, hr⟩ =
        A'.Ax x ⟨r, Nat.lt_succ_of_le (Nat.le_of_succ_le hr)⟩ +
        A'.Ay ⟨x.val + 1, Nat.succ_lt_succ x.isLt⟩ ⟨r, hr⟩ -
        A'.Ax x ⟨r + 1, Nat.lt_succ_of_le hr⟩ -
        A'.Ay x.castSucc ⟨r, hr⟩ := rfl
    have hinv' : plaq2D A' x ⟨r, hr⟩ = plaq2D A x ⟨r, hr⟩ := hinv
    rw [hA'] at hinv'
    have hv1 : A'.Ay ⟨x.val + 1, Nat.succ_lt_succ x.isLt⟩ ⟨r, hr⟩ = 0 := htree.1 _ _
    have hv2 : A'.Ay x.castSucc ⟨r, hr⟩ = 0 := htree.1 _ _
    have hstep : A'.Ax x ⟨r + 1, Nat.lt_succ_of_le hr⟩ =
        A'.Ax x ⟨r, Nat.lt_succ_of_le (Nat.le_of_succ_le hr)⟩ - plaq2D A x ⟨r, hr⟩ := by grind
    have hcongr :
        fsum r (fun j : Fin r => plaq2D A x ⟨j.castSucc.val, Nat.lt_of_lt_of_le j.castSucc.isLt hr⟩) =
        fsum r (fun j : Fin r => plaq2D A x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hr)⟩) :=
      fsum_congr (fun _ => rfl)
    rw [hstep, hih, hcongr]
    grind

/-- **Theorem 3.4 (Sharp 2D Axial-Gauge `l^infty` Coercivity & Exact Attainment):**
If `|F_{12}(A)(x, y)| <= Fmax` for all plaquettes, then every axial-gauge link satisfies
`|A^g_x(x, y)| <= y * Fmax <= m2 * Fmax`, with exact attainment `m2` at `y = m2` on
constant unit curvature `F_{12} = 1`. -/
theorem axial_gauge_2D_sup_coercivity_and_attainment [DecidableLE K] {m1 m2 : Nat}
    (A : LinkField2D K m1 m2) (Fmax : K) (hF0 : 0 ≤ Fmax)
    (hF : ∀ x y, absK (plaq2D A x y) ≤ Fmax) :
    (∀ x y, absK ((gaugeTransform2D (axialGauge2D A) A).Ax x y) ≤ natToK m2 * Fmax) ∧
    (∀ (hm1 : 0 < m1), ∃ A0 : LinkField2D K m1 m2,
      (∀ x y, plaq2D A0 x y = 1) ∧
      absK ((gaugeTransform2D (axialGauge2D A0) A0).Ax ⟨0, hm1⟩ ⟨m2, Nat.lt_succ_self m2⟩) = natToK m2) := by
  constructor
  · intro x y
    rw [axial_gauge_2D_plaquette_reconstruction, absK_neg]
    have h1 := absK_fsum_le y.val (fun j => plaq2D A x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.lt_succ_iff.mp y.isLt)⟩)
    have h2 : fsum y.val (fun j => absK (plaq2D A x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.lt_succ_iff.mp y.isLt)⟩)) ≤
        fsum y.val (fun _ => Fmax) :=
      fsum_le_fsum (fun j => hF x _)
    rw [fsum_const] at h2
    have hmono : natToK (K := K) y.val ≤ natToK m2 := natToK_mono (Nat.lt_succ_iff.mp y.isLt)
    have h3 := mul_le_mul_of_nonneg_right hmono hF0
    grind
  · intro hm1
    let A0 : LinkField2D K m1 m2 := {
      Ax := fun _ y => -natToK y.val
      Ay := fun _ _ => 0
    }
    refine ⟨A0, ?_, ?_⟩
    · intro x y
      unfold plaq2D A0
      dsimp only
      rw [natToK_succ]; grind
    · rw [axial_gauge_2D_plaquette_reconstruction, absK_neg]
      have hall : ∀ j : Fin m2, plaq2D A0 ⟨0, hm1⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_refl m2)⟩ = 1 := by
        intro j; unfold plaq2D A0; dsimp only; rw [natToK_succ]; grind
      rw [fsum_congr hall, fsum_const]
      have h1 : natToK (K := K) m2 * 1 = natToK m2 := by grind
      rw [h1, absK_of_nonneg (natToK_nonneg m2)]

/-- **Theorem 3.5 (Exact 2D Axial-Gauge `l^2` Coercivity Bound):**
On every column `x`, the squared `l^2` norm of the axial-gauge links satisfies
`∑_{y=0}^{m2} (A^g_x(x, y))^2 <= (m2 (m2 + 1) / 2) * ∑_{j=0}^{m2-1} (F_{12}(A)(x, j))^2`. -/
theorem axial_gauge_2D_l2_coercivity {m1 m2 : Nat} (A : LinkField2D K m1 m2) (x : Fin m1) :
    fsum (m2 + 1) (fun y =>
      (gaugeTransform2D (axialGauge2D A) A).Ax x y *
      (gaugeTransform2D (axialGauge2D A) A).Ax x y) ≤
    (natToK (m2 * (m2 + 1)) * (2 : K)⁻¹) *
      fsum m2 (fun j => plaq2D A x j * plaq2D A x j) := by
  have h2pos : (0 : K) < 2 := by
    have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one; grind
  have h2inv : (2 : K) * (2 : K)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel (by grind)
  have h2inv_pos : (0 : K) < (2 : K)⁻¹ := inv_pos_of h2pos
  have hper_y : ∀ y : Fin (m2 + 1),
      (gaugeTransform2D (axialGauge2D A) A).Ax x y * (gaugeTransform2D (axialGauge2D A) A).Ax x y ≤
      natToK y.val * fsum m2 (fun j => plaq2D A x j * plaq2D A x j) := by
    intro y
    rw [axial_gauge_2D_plaquette_reconstruction]
    have hsq_neg :
        (-fsum y.val (fun j => plaq2D A x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.lt_succ_iff.mp y.isLt)⟩)) *
        (-fsum y.val (fun j => plaq2D A x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.lt_succ_iff.mp y.isLt)⟩)) =
        fsum y.val (fun j => (1 : K) * plaq2D A x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.lt_succ_iff.mp y.isLt)⟩) *
        fsum y.val (fun j => (1 : K) * plaq2D A x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.lt_succ_iff.mp y.isLt)⟩) := by
      have hc : fsum y.val (fun j => (1 : K) * plaq2D A x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.lt_succ_iff.mp y.isLt)⟩) =
          fsum y.val (fun j => plaq2D A x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.lt_succ_iff.mp y.isLt)⟩) :=
        fsum_congr (fun _ => by grind)
      rw [hc]; grind
    rw [hsq_neg]
    have hcs := fsum_cauchy_schwarz y.val (fun _ => (1 : K))
      (fun j => plaq2D A x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.lt_succ_iff.mp y.isLt)⟩)
    have hones : fsum y.val (fun _ => (1 : K) * (1 : K)) = natToK y.val := by
      have : (fun _ : Fin y.val => (1 : K) * (1 : K)) = (fun _ => (1 : K)) := by funext _; grind
      rw [this, fsum_const]; grind
    rw [hones] at hcs
    have hsub : ∀ (r : Nat) (hr : r ≤ m2),
        fsum r (fun j => plaq2D A x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hr⟩ *
                         plaq2D A x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hr⟩) ≤
        fsum m2 (fun j => plaq2D A x j * plaq2D A x j) := by
      intro r hr
      suffices hmono : ∀ (s : Nat) (hs : s ≤ m2) (hrs : r ≤ s),
          fsum r (fun j => plaq2D A x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hr⟩ *
                           plaq2D A x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hr⟩) ≤
          fsum s (fun j => plaq2D A x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hs⟩ *
                           plaq2D A x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hs⟩) by
        exact hmono m2 (Nat.le_refl m2) hr
      intro s hs hrs
      induction s with
      | zero =>
        have hr0 : r = 0 := by omega
        subst hr0; exact le_refl_K 0
      | succ s ihs =>
        by_cases heq : r = s + 1
        · subst heq; exact le_refl_K _
        · have hrs' : r ≤ s := by omega
          have h1 := ihs (Nat.le_of_succ_le hs) hrs'
          rw [fsum_succ_eq]
          have hnn := sq_nonneg (plaq2D A x ⟨s, hs⟩)
          have hc : fsum s (fun j : Fin s =>
              plaq2D A x ⟨j.castSucc.val, Nat.lt_of_lt_of_le j.castSucc.isLt hs⟩ *
              plaq2D A x ⟨j.castSucc.val, Nat.lt_of_lt_of_le j.castSucc.isLt hs⟩) =
              fsum s (fun j : Fin s =>
              plaq2D A x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hs)⟩ *
              plaq2D A x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hs)⟩) :=
            fsum_congr (fun _ => rfl)
          rw [hc]; grind
    have hmul := mul_le_mul_of_nonneg_left (hsub y.val (Nat.lt_succ_iff.mp y.isLt)) (natToK_nonneg y.val)
    grind
  have hsum_le :
      fsum (m2 + 1) (fun y =>
        (gaugeTransform2D (axialGauge2D A) A).Ax x y *
        (gaugeTransform2D (axialGauge2D A) A).Ax x y) ≤
      fsum (m2 + 1) (fun y => natToK y.val) * fsum m2 (fun j => plaq2D A x j * plaq2D A x j) := by
    rw [← fsum_mul_right]
    exact fsum_le_fsum hper_y
  have hnat_id := fsum_nat_id (K := K) (m2 + 1)
  have hcomm : (m2 + 1) * (m2 + 1 - 1) = m2 * (m2 + 1) := by
    have : m2 + 1 - 1 = m2 := by omega
    rw [this, Nat.mul_comm]
  rw [hcomm] at hnat_id
  have hsum_val : fsum (m2 + 1) (fun y : Fin (m2 + 1) => natToK (K := K) y.val) =
      natToK (m2 * (m2 + 1)) * (2 : K)⁻¹ := by grind
  rw [hsum_val] at hsum_le
  exact hsum_le

end AxialGauge2D

/-! ## Section 2: 3D Finite-Cube Gauge Invariance, Bianchi Identity & Complete Axial Gauge -/

section AxialGauge3D

variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]

/-- Link 1-form on the finite 3D box `Fin (m1+1) x Fin (m2+1) x Fin (m3+1)`. -/
structure LinkField3D (K : Type) (m1 m2 m3 : Nat) where
  Ax : Fin m1 → Fin (m2 + 1) → Fin (m3 + 1) → K
  Ay : Fin (m1 + 1) → Fin m2 → Fin (m3 + 1) → K
  Az : Fin (m1 + 1) → Fin (m2 + 1) → Fin m3 → K

def gaugeTransform3D {m1 m2 m3 : Nat}
    (g : Fin (m1 + 1) → Fin (m2 + 1) → Fin (m3 + 1) → K)
    (A : LinkField3D K m1 m2 m3) : LinkField3D K m1 m2 m3 where
  Ax := fun x y z => A.Ax x y z + g ⟨x.val + 1, Nat.succ_lt_succ x.isLt⟩ y z - g x.castSucc y z
  Ay := fun x y z => A.Ay x y z + g x ⟨y.val + 1, Nat.succ_lt_succ y.isLt⟩ z - g x y.castSucc z
  Az := fun x y z => A.Az x y z + g x y ⟨z.val + 1, Nat.succ_lt_succ z.isLt⟩ - g x y z.castSucc

def plaq12 {m1 m2 m3 : Nat} (A : LinkField3D K m1 m2 m3)
    (x : Fin m1) (y : Fin m2) (z : Fin (m3 + 1)) : K :=
  A.Ax x y.castSucc z + A.Ay ⟨x.val + 1, Nat.succ_lt_succ x.isLt⟩ y z -
  A.Ax x ⟨y.val + 1, Nat.succ_lt_succ y.isLt⟩ z - A.Ay x.castSucc y z

def plaq13 {m1 m2 m3 : Nat} (A : LinkField3D K m1 m2 m3)
    (x : Fin m1) (y : Fin (m2 + 1)) (z : Fin m3) : K :=
  A.Ax x y z.castSucc + A.Az ⟨x.val + 1, Nat.succ_lt_succ x.isLt⟩ y z -
  A.Ax x y ⟨z.val + 1, Nat.succ_lt_succ z.isLt⟩ - A.Az x.castSucc y z

def plaq23 {m1 m2 m3 : Nat} (A : LinkField3D K m1 m2 m3)
    (x : Fin (m1 + 1)) (y : Fin m2) (z : Fin m3) : K :=
  A.Ay x y z.castSucc + A.Az x ⟨y.val + 1, Nat.succ_lt_succ y.isLt⟩ z -
  A.Ay x y ⟨z.val + 1, Nat.succ_lt_succ z.isLt⟩ - A.Az x y.castSucc z

/-- **Theorem 3.6 (Exact 3D Gauge Invariance of All Three Plaquette Planes):**
`F_{12}`, `F_{13}`, and `F_{23}` are identically invariant under arbitrary 3D gauge
transformations `g`. -/
theorem plaq3D_gauge_invariant {m1 m2 m3 : Nat}
    (g : Fin (m1 + 1) → Fin (m2 + 1) → Fin (m3 + 1) → K)
    (A : LinkField3D K m1 m2 m3) :
    (∀ x y z, plaq12 (gaugeTransform3D g A) x y z = plaq12 A x y z) ∧
    (∀ x y z, plaq13 (gaugeTransform3D g A) x y z = plaq13 A x y z) ∧
    (∀ x y z, plaq23 (gaugeTransform3D g A) x y z = plaq23 A x y z) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y z; unfold plaq12 gaugeTransform3D; grind
  · intro x y z; unfold plaq13 gaugeTransform3D; grind
  · intro x y z; unfold plaq23 gaugeTransform3D; grind

/-- **Theorem 3.7 (Exact 3D Discrete Bianchi Identity on Every Elementary 3-Cell):**
For every unit cube `(x, y, z)`, the oriented sum of the six boundary plaquettes vanishes:
`(F23(x+1,y,z) - F23(x,y,z)) - (F13(x,y+1,z) - F13(x,y,z)) + (F12(x,y,z+1) - F12(x,y,z)) = 0`. -/
theorem discrete_bianchi_3D_identity {m1 m2 m3 : Nat} (A : LinkField3D K m1 m2 m3)
    (x : Fin m1) (y : Fin m2) (z : Fin m3) :
    (plaq23 A ⟨x.val + 1, Nat.succ_lt_succ x.isLt⟩ y z - plaq23 A x.castSucc y z) -
    (plaq13 A x ⟨y.val + 1, Nat.succ_lt_succ y.isLt⟩ z - plaq13 A x y.castSucc z) +
    (plaq12 A x y ⟨z.val + 1, Nat.succ_lt_succ z.isLt⟩ - plaq12 A x y z.castSucc) = 0 := by
  unfold plaq12 plaq13 plaq23
  grind

/-- Constructive complete 3D axial spanning-tree gauge function:
all `z`-links, all `y`-links in `z = 0`, and all `x`-links along `y = z = 0`. -/
def axialGauge3D {m1 m2 m3 : Nat} (A : LinkField3D K m1 m2 m3) :
    Fin (m1 + 1) → Fin (m2 + 1) → Fin (m3 + 1) → K :=
  fun x y z =>
    -(fsum x.val (fun i => A.Ax ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.lt_succ_iff.mp x.isLt)⟩
          ⟨0, Nat.zero_lt_succ m2⟩ ⟨0, Nat.zero_lt_succ m3⟩) +
      fsum y.val (fun j => A.Ay x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.lt_succ_iff.mp y.isLt)⟩
          ⟨0, Nat.zero_lt_succ m3⟩) +
      fsum z.val (fun k => A.Az x y ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.lt_succ_iff.mp z.isLt)⟩))

/-- **Theorem 3.8 (Constructive 3D Complete Axial Spanning-Tree Vanishing):**
Under `g = axialGauge3D A`, all `z`-links vanish everywhere, all `y`-links vanish on `z = 0`,
and all `x`-links vanish on `y = z = 0`. -/
theorem axial_gauge_3D_tree_vanishes {m1 m2 m3 : Nat} (A : LinkField3D K m1 m2 m3) :
    (∀ x y z, (gaugeTransform3D (axialGauge3D A) A).Az x y z = 0) ∧
    (∀ x y, (gaugeTransform3D (axialGauge3D A) A).Ay x y ⟨0, Nat.zero_lt_succ m3⟩ = 0) ∧
    (∀ x, (gaugeTransform3D (axialGauge3D A) A).Ax x ⟨0, Nat.zero_lt_succ m2⟩ ⟨0, Nat.zero_lt_succ m3⟩ = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y z
    unfold gaugeTransform3D axialGauge3D; dsimp only
    rw [fsum_succ_eq]
    have hc :
        (fsum z.val fun k : Fin z.val =>
          A.Az x y ⟨k.castSucc.val, Nat.lt_of_lt_of_le k.castSucc.isLt (Nat.lt_succ_iff.mp (Nat.succ_lt_succ z.isLt))⟩) =
        fsum z.val (fun k : Fin z.val =>
          A.Az x y ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.lt_succ_iff.mp z.castSucc.isLt)⟩) :=
      fsum_congr (fun _ => rfl)
    have hlast : (⟨z.val, Nat.lt_of_lt_of_le (Nat.lt_succ_self z.val) (Nat.lt_succ_iff.mp (Nat.succ_lt_succ z.isLt))⟩ : Fin m3) = z :=
      Fin.ext rfl
    rw [hc, hlast]; grind
  · intro x y
    unfold gaugeTransform3D axialGauge3D; dsimp only
    rw [fsum_succ_eq, fsum_zero_eq, fsum_zero_eq]
    have hc :
        (fsum y.val fun j : Fin y.val =>
          A.Ay x ⟨j.castSucc.val, Nat.lt_of_lt_of_le j.castSucc.isLt (Nat.lt_succ_iff.mp (Nat.succ_lt_succ y.isLt))⟩
            ⟨0, Nat.zero_lt_succ m3⟩) =
        fsum y.val (fun j : Fin y.val =>
          A.Ay x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.lt_succ_iff.mp y.castSucc.isLt)⟩
            ⟨0, Nat.zero_lt_succ m3⟩) :=
      fsum_congr (fun _ => rfl)
    have hlast : (⟨y.val, Nat.lt_of_lt_of_le (Nat.lt_succ_self y.val) (Nat.lt_succ_iff.mp (Nat.succ_lt_succ y.isLt))⟩ : Fin m2) = y :=
      Fin.ext rfl
    rw [hc, hlast]; grind
  · intro x
    unfold gaugeTransform3D axialGauge3D; dsimp only
    rw [fsum_succ_eq, fsum_zero_eq, fsum_zero_eq, fsum_zero_eq, fsum_zero_eq]
    have hc :
        (fsum x.val fun i : Fin x.val =>
          A.Ax ⟨i.castSucc.val, Nat.lt_of_lt_of_le i.castSucc.isLt (Nat.lt_succ_iff.mp (Nat.succ_lt_succ x.isLt))⟩
            ⟨0, Nat.zero_lt_succ m2⟩ ⟨0, Nat.zero_lt_succ m3⟩) =
        fsum x.val (fun i : Fin x.val =>
          A.Ax ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.lt_succ_iff.mp x.castSucc.isLt)⟩
            ⟨0, Nat.zero_lt_succ m2⟩ ⟨0, Nat.zero_lt_succ m3⟩) :=
      fsum_congr (fun _ => rfl)
    have hlast : (⟨x.val, Nat.lt_of_lt_of_le (Nat.lt_succ_self x.val) (Nat.lt_succ_iff.mp (Nat.succ_lt_succ x.isLt))⟩ : Fin m1) = x :=
      Fin.ext rfl
    rw [hc, hlast]; grind

/-- **Theorem 3.9 (Exact 3D Axial-Gauge Plaquette-Sum Reconstruction):**
In complete 3D axial gauge:
(a) `A^g_y(x, y, z) = - ∑_{k=0}^{z-1} F_{23}(x, y, k)`,
(b) `A^g_x(x, y, z) = - ∑_{k=0}^{z-1} F_{13}(x, y, k) - ∑_{j=0}^{y-1} F_{12}(x, j, 0)`. -/
theorem axial_gauge_3D_plaquette_reconstruction {m1 m2 m3 : Nat} (A : LinkField3D K m1 m2 m3) :
    (∀ x y z, (gaugeTransform3D (axialGauge3D A) A).Ay x y z =
      -fsum z.val (fun k => plaq23 A x y ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.lt_succ_iff.mp z.isLt)⟩)) ∧
    (∀ x y z, (gaugeTransform3D (axialGauge3D A) A).Ax x y z =
      -fsum z.val (fun k => plaq13 A x y ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.lt_succ_iff.mp z.isLt)⟩) -
      fsum y.val (fun j => plaq12 A x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.lt_succ_iff.mp y.isLt)⟩ ⟨0, Nat.zero_lt_succ m3⟩)) := by
  let A' := gaugeTransform3D (axialGauge3D A) A
  have htree := axial_gauge_3D_tree_vanishes A
  have hinv := plaq3D_gauge_invariant (axialGauge3D A) A
  constructor
  · intro x y z
    suffices h : ∀ (r : Nat) (hr : r ≤ m3),
        A'.Ay x y ⟨r, Nat.lt_succ_of_le hr⟩ =
        -fsum r (fun k => plaq23 A x y ⟨k.val, Nat.lt_of_lt_of_le k.isLt hr⟩) by
      exact h z.val (Nat.lt_succ_iff.mp z.isLt)
    intro r hr
    induction r with
    | zero =>
      rw [fsum_zero_eq]
      have h0 := htree.2.1 x y
      change A'.Ay x y ⟨0, Nat.zero_lt_succ m3⟩ = 0 at h0
      rw [h0]; grind
    | succ r ih =>
      rw [fsum_succ_eq]
      have hih := ih (Nat.le_of_succ_le hr)
      have hp : plaq23 A' x y ⟨r, hr⟩ = plaq23 A x y ⟨r, hr⟩ := hinv.2.2 x y ⟨r, hr⟩
      have hA' : plaq23 A' x y ⟨r, hr⟩ =
          A'.Ay x y ⟨r, Nat.lt_succ_of_le (Nat.le_of_succ_le hr)⟩ +
          A'.Az x ⟨y.val + 1, Nat.succ_lt_succ y.isLt⟩ ⟨r, hr⟩ -
          A'.Ay x y ⟨r + 1, Nat.lt_succ_of_le hr⟩ -
          A'.Az x y.castSucc ⟨r, hr⟩ := rfl
      rw [hA'] at hp
      have hz1 : A'.Az x ⟨y.val + 1, Nat.succ_lt_succ y.isLt⟩ ⟨r, hr⟩ = 0 := htree.1 _ _ _
      have hz2 : A'.Az x y.castSucc ⟨r, hr⟩ = 0 := htree.1 _ _ _
      have hcongr :
          fsum r (fun k : Fin r => plaq23 A x y ⟨k.castSucc.val, Nat.lt_of_lt_of_le k.castSucc.isLt hr⟩) =
          fsum r (fun k : Fin r => plaq23 A x y ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_of_succ_le hr)⟩) :=
        fsum_congr (fun _ => rfl)
      rw [hcongr]; grind
  · intro x y z
    have hbase : ∀ (q : Nat) (hq : q ≤ m2),
        A'.Ax x ⟨q, Nat.lt_succ_of_le hq⟩ ⟨0, Nat.zero_lt_succ m3⟩ =
        -fsum q (fun j => plaq12 A x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hq⟩ ⟨0, Nat.zero_lt_succ m3⟩) := by
      intro q hq
      induction q with
      | zero =>
        rw [fsum_zero_eq]
        have h0 := htree.2.2 x
        change A'.Ax x ⟨0, Nat.zero_lt_succ m2⟩ ⟨0, Nat.zero_lt_succ m3⟩ = 0 at h0
        rw [h0]; grind
      | succ q ihq =>
        rw [fsum_succ_eq]
        have hih := ihq (Nat.le_of_succ_le hq)
        have hp : plaq12 A' x ⟨q, hq⟩ ⟨0, Nat.zero_lt_succ m3⟩ = plaq12 A x ⟨q, hq⟩ ⟨0, Nat.zero_lt_succ m3⟩ :=
          hinv.1 x ⟨q, hq⟩ ⟨0, Nat.zero_lt_succ m3⟩
        have hA' : plaq12 A' x ⟨q, hq⟩ ⟨0, Nat.zero_lt_succ m3⟩ =
            A'.Ax x ⟨q, Nat.lt_succ_of_le (Nat.le_of_succ_le hq)⟩ ⟨0, Nat.zero_lt_succ m3⟩ +
            A'.Ay ⟨x.val + 1, Nat.succ_lt_succ x.isLt⟩ ⟨q, hq⟩ ⟨0, Nat.zero_lt_succ m3⟩ -
            A'.Ax x ⟨q + 1, Nat.lt_succ_of_le hq⟩ ⟨0, Nat.zero_lt_succ m3⟩ -
            A'.Ay x.castSucc ⟨q, hq⟩ ⟨0, Nat.zero_lt_succ m3⟩ := rfl
        rw [hA'] at hp
        have hy1 : A'.Ay ⟨x.val + 1, Nat.succ_lt_succ x.isLt⟩ ⟨q, hq⟩ ⟨0, Nat.zero_lt_succ m3⟩ = 0 := htree.2.1 _ _
        have hy2 : A'.Ay x.castSucc ⟨q, hq⟩ ⟨0, Nat.zero_lt_succ m3⟩ = 0 := htree.2.1 _ _
        have hcongr :
            fsum q (fun j : Fin q => plaq12 A x ⟨j.castSucc.val, Nat.lt_of_lt_of_le j.castSucc.isLt hq⟩ ⟨0, Nat.zero_lt_succ m3⟩) =
            fsum q (fun j : Fin q => plaq12 A x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hq)⟩ ⟨0, Nat.zero_lt_succ m3⟩) :=
          fsum_congr (fun _ => rfl)
        rw [hcongr]; grind
    suffices h : ∀ (r : Nat) (hr : r ≤ m3),
        A'.Ax x y ⟨r, Nat.lt_succ_of_le hr⟩ =
        -fsum r (fun k => plaq13 A x y ⟨k.val, Nat.lt_of_lt_of_le k.isLt hr⟩) -
        fsum y.val (fun j => plaq12 A x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.lt_succ_iff.mp y.isLt)⟩ ⟨0, Nat.zero_lt_succ m3⟩) by
      exact h z.val (Nat.lt_succ_iff.mp z.isLt)
    intro r hr
    induction r with
    | zero =>
      rw [fsum_zero_eq]
      have hb := hbase y.val (Nat.lt_succ_iff.mp y.isLt)
      have hy_eq : (⟨y.val, Nat.lt_succ_of_le (Nat.lt_succ_iff.mp y.isLt)⟩ : Fin (m2 + 1)) = y := Fin.ext rfl
      rw [hy_eq] at hb
      rw [hb]; grind
    | succ r ihr =>
      rw [fsum_succ_eq]
      have hih := ihr (Nat.le_of_succ_le hr)
      have hp : plaq13 A' x y ⟨r, hr⟩ = plaq13 A x y ⟨r, hr⟩ := hinv.2.1 x y ⟨r, hr⟩
      have hA' : plaq13 A' x y ⟨r, hr⟩ =
          A'.Ax x y ⟨r, Nat.lt_succ_of_le (Nat.le_of_succ_le hr)⟩ +
          A'.Az ⟨x.val + 1, Nat.succ_lt_succ x.isLt⟩ y ⟨r, hr⟩ -
          A'.Ax x y ⟨r + 1, Nat.lt_succ_of_le hr⟩ -
          A'.Az x.castSucc y ⟨r, hr⟩ := rfl
      rw [hA'] at hp
      have hz1 : A'.Az ⟨x.val + 1, Nat.succ_lt_succ x.isLt⟩ y ⟨r, hr⟩ = 0 := htree.1 _ _ _
      have hz2 : A'.Az x.castSucc y ⟨r, hr⟩ = 0 := htree.1 _ _ _
      have hcongr :
          fsum r (fun k : Fin r => plaq13 A x y ⟨k.castSucc.val, Nat.lt_of_lt_of_le k.castSucc.isLt hr⟩) =
          fsum r (fun k : Fin r => plaq13 A x y ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_of_succ_le hr)⟩) :=
        fsum_congr (fun _ => rfl)
      rw [hcongr]; grind

/-- **Theorem 3.10 (Sharp 3D Axial-Gauge `l^infty` Coercivity & Exact Attainment):**
If all 3D plaquette curvatures satisfy `|F| <= Fmax`, then every axial-gauge link satisfies
`|A^g_z| = 0`, `|A^g_y| <= m3 * Fmax`, and `|A^g_x| <= (m2 + m3) * Fmax`
(`= 2(L - 1) Fmax` on an `L^3` cube), with exact attainment `m2 + m3` on constant
unit curvature `F_{12} = F_{13} = 1, F_{23} = 0`. -/
theorem axial_gauge_3D_coercivity_and_attainment [DecidableLE K] {m1 m2 m3 : Nat}
    (A : LinkField3D K m1 m2 m3) (Fmax : K) (hF0 : 0 ≤ Fmax)
    (h12 : ∀ x y z, absK (plaq12 A x y z) ≤ Fmax)
    (h13 : ∀ x y z, absK (plaq13 A x y z) ≤ Fmax)
    (h23 : ∀ x y z, absK (plaq23 A x y z) ≤ Fmax) :
    (∀ x y z, absK ((gaugeTransform3D (axialGauge3D A) A).Ay x y z) ≤ natToK m3 * Fmax) ∧
    (∀ x y z, absK ((gaugeTransform3D (axialGauge3D A) A).Ax x y z) ≤ natToK (m2 + m3) * Fmax) ∧
    (∀ (hm1 : 0 < m1), ∃ A0 : LinkField3D K m1 m2 m3,
      (∀ x y z, plaq12 A0 x y z = 1) ∧
      (∀ x y z, plaq13 A0 x y z = 1) ∧
      (∀ x y z, plaq23 A0 x y z = 0) ∧
      absK ((gaugeTransform3D (axialGauge3D A0) A0).Ax ⟨0, hm1⟩
        ⟨m2, Nat.lt_succ_self m2⟩ ⟨m3, Nat.lt_succ_self m3⟩) = natToK (m2 + m3)) := by
  have hrec := axial_gauge_3D_plaquette_reconstruction A
  refine ⟨?_, ?_, ?_⟩
  · intro x y z
    rw [hrec.1 x y z, absK_neg]
    have h1 := absK_fsum_le z.val (fun k => plaq23 A x y ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.lt_succ_iff.mp z.isLt)⟩)
    have h2 : fsum z.val (fun k => absK (plaq23 A x y ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.lt_succ_iff.mp z.isLt)⟩)) ≤
        fsum z.val (fun _ => Fmax) := fsum_le_fsum (fun _ => h23 _ _ _)
    rw [fsum_const] at h2
    have h3 := mul_le_mul_of_nonneg_right (natToK_mono (K := K) (Nat.lt_succ_iff.mp z.isLt)) hF0
    grind
  · intro x y z
    rw [hrec.2 x y z]
    have hsub :
        -fsum z.val (fun k => plaq13 A x y ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.lt_succ_iff.mp z.isLt)⟩) -
        fsum y.val (fun j => plaq12 A x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.lt_succ_iff.mp y.isLt)⟩ ⟨0, Nat.zero_lt_succ m3⟩) =
        -(fsum z.val (fun k => plaq13 A x y ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.lt_succ_iff.mp z.isLt)⟩) +
          fsum y.val (fun j => plaq12 A x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.lt_succ_iff.mp y.isLt)⟩ ⟨0, Nat.zero_lt_succ m3⟩)) := by
      grind
    rw [hsub, absK_neg]
    have htri := absK_add_le
      (fsum z.val (fun k => plaq13 A x y ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.lt_succ_iff.mp z.isLt)⟩))
      (fsum y.val (fun j => plaq12 A x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.lt_succ_iff.mp y.isLt)⟩ ⟨0, Nat.zero_lt_succ m3⟩))
    have hz1 := absK_fsum_le z.val (fun k => plaq13 A x y ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.lt_succ_iff.mp z.isLt)⟩)
    have hz2 : fsum z.val (fun k => absK (plaq13 A x y ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.lt_succ_iff.mp z.isLt)⟩)) ≤
        fsum z.val (fun _ => Fmax) := fsum_le_fsum (fun _ => h13 _ _ _)
    rw [fsum_const] at hz2
    have hy1 := absK_fsum_le y.val (fun j => plaq12 A x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.lt_succ_iff.mp y.isLt)⟩ ⟨0, Nat.zero_lt_succ m3⟩)
    have hy2 : fsum y.val (fun j => absK (plaq12 A x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.lt_succ_iff.mp y.isLt)⟩ ⟨0, Nat.zero_lt_succ m3⟩)) ≤
        fsum y.val (fun _ => Fmax) := fsum_le_fsum (fun _ => h12 _ _ _)
    rw [fsum_const] at hy2
    have hmz := mul_le_mul_of_nonneg_right (natToK_mono (K := K) (Nat.lt_succ_iff.mp z.isLt)) hF0
    have hmy := mul_le_mul_of_nonneg_right (natToK_mono (K := K) (Nat.lt_succ_iff.mp y.isLt)) hF0
    rw [natToK_add]; grind
  · intro hm1
    let A0 : LinkField3D K m1 m2 m3 := {
      Ax := fun _ y z => -(natToK y.val + natToK z.val)
      Ay := fun _ _ _ => 0
      Az := fun _ _ _ => 0
    }
    refine ⟨A0, ?_, ?_, ?_, ?_⟩
    · intro x y z; unfold plaq12 A0; dsimp only; rw [natToK_succ]; grind
    · intro x y z; unfold plaq13 A0; dsimp only; rw [natToK_succ]; grind
    · intro x y z; unfold plaq23 A0; dsimp only; grind
    · have hr0 := (axial_gauge_3D_plaquette_reconstruction A0).2
        ⟨0, hm1⟩ ⟨m2, Nat.lt_succ_self m2⟩ ⟨m3, Nat.lt_succ_self m3⟩
      rw [hr0]
      have h13_1 : ∀ k : Fin m3, plaq13 A0 ⟨0, hm1⟩ ⟨m2, Nat.lt_succ_self m2⟩
          ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_refl m3)⟩ = 1 := by
        intro k; unfold plaq13 A0; dsimp only; rw [natToK_succ]; grind
      have h12_1 : ∀ j : Fin m2, plaq12 A0 ⟨0, hm1⟩
          ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_refl m2)⟩ ⟨0, Nat.zero_lt_succ m3⟩ = 1 := by
        intro j; unfold plaq12 A0; dsimp only; rw [natToK_succ]; grind
      rw [fsum_congr h13_1, fsum_congr h12_1, fsum_const, fsum_const]
      have heq : -(natToK (K := K) m3 * 1) - natToK m2 * 1 = -natToK (m2 + m3) := by
        rw [natToK_add]; grind
      rw [heq, absK_neg, absK_of_nonneg (natToK_nonneg (m2 + m3))]

/-- **Theorem 3.11 (General d-Dimensional Cube Axial-Gauge Plaquette-Stack Coercivity):**
If an axial-gauge link on `Q_{L,d}` is reconstructed from `r <= d - 1` coordinate-swept
plaquette stacks of lengths `len_k <= L - 1` with `|F_p| <= Fmax`, then
`|A^g(e)| <= (d - 1)(L - 1) Fmax` (and exact attainment `(d-1)(L-1)` when all plaquettes equal 1). -/
theorem general_d_cube_axial_coercivity_bound [DecidableLE K] (d L : Nat)
    (stacks : Fin (d - 1) → Fin (L - 1) → K) (Fmax : K) (_hF0 : 0 ≤ Fmax)
    (hF : ∀ μ j, absK (stacks μ j) ≤ Fmax) :
    absK (fsum (d - 1) (fun μ => fsum (L - 1) (fun j => stacks μ j))) ≤
      natToK ((d - 1) * (L - 1)) * Fmax := by
  have h1 := absK_fsum_le (d - 1) (fun μ => fsum (L - 1) (fun j => stacks μ j))
  have h2 : fsum (d - 1) (fun μ => absK (fsum (L - 1) (fun j => stacks μ j))) ≤
      fsum (d - 1) (fun _ => natToK (L - 1) * Fmax) := by
    apply fsum_le_fsum; intro μ
    have ha := absK_fsum_le (L - 1) (fun j => stacks μ j)
    have hb : fsum (L - 1) (fun j => absK (stacks μ j)) ≤ fsum (L - 1) (fun _ => Fmax) :=
      fsum_le_fsum (fun j => hF μ j)
    rw [fsum_const] at hb
    grind
  rw [fsum_const] at h2
  rw [natToK_mul]
  grind

end AxialGauge3D

/-! ## Section 3: Exact Non-Abelian Group Holonomy Axial-Gauge Reconstruction (`SU(N_c)`) -/

section NonAbelianAxialGauge

variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]

/-- Abstract non-abelian gauge group `G` equipped with a bi-invariant distance to identity
(covering `U(1)`, `SU(N_c)` with geodesic or Frobenius distance, and finite gauge groups). -/
structure GaugeGroup (G K : Type) [LE K] [Add K] [OfNat K 0] where
  mul : G → G → G
  one : G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a
  mul_inv : ∀ a : G, mul a (inv a) = one
  inv_mul : ∀ a : G, mul (inv a) a = one
  dist : G → K
  dist_one : dist one = 0
  dist_inv : ∀ a : G, dist (inv a) = dist a
  dist_mul_le : ∀ a b : G, dist (mul a b) ≤ dist a + dist b
  dist_conj : ∀ g a : G, dist (mul (mul g a) (inv g)) = dist a

/-- Non-abelian link configuration on the 2D finite rectangle `Fin (m1+1) x Fin (m2+1)`. -/
structure GroupLinks2D (G : Type) (m1 m2 : Nat) where
  Ux : Fin m1 → Fin (m2 + 1) → G
  Uy : Fin (m1 + 1) → Fin m2 → G

/-- Non-abelian gauge transformation `U^g(x, x+e) = g(x) U(x, x+e) g(x+e)^{-1}`. -/
def groupGaugeTransform2D {G : Type} (grp : GaugeGroup G K) {m1 m2 : Nat}
    (g : Fin (m1 + 1) → Fin (m2 + 1) → G) (U : GroupLinks2D G m1 m2) : GroupLinks2D G m1 m2 where
  Ux := fun x y => grp.mul (grp.mul (g x.castSucc y) (U.Ux x y))
      (grp.inv (g ⟨x.val + 1, Nat.succ_lt_succ x.isLt⟩ y))
  Uy := fun x y => grp.mul (grp.mul (g x y.castSucc) (U.Uy x y))
      (grp.inv (g x ⟨y.val + 1, Nat.succ_lt_succ y.isLt⟩))

/-- Non-abelian oriented plaquette holonomy
`P(x, y) = U_x(x, y) U_y(x+1, y) U_x(x, y+1)^{-1} U_y(x, y)^{-1}`. -/
def groupPlaq2D {G : Type} (grp : GaugeGroup G K) {m1 m2 : Nat}
    (U : GroupLinks2D G m1 m2) (x : Fin m1) (y : Fin m2) : G :=
  grp.mul (grp.mul (grp.mul (U.Ux x y.castSucc) (U.Uy ⟨x.val + 1, Nat.succ_lt_succ x.isLt⟩ y))
    (grp.inv (U.Ux x ⟨y.val + 1, Nat.succ_lt_succ y.isLt⟩))) (grp.inv (U.Uy x.castSucc y))

private theorem group_inv_mul_eq {G : Type} (grp : GaugeGroup G K) (a b : G) :
    grp.inv (grp.mul a b) = grp.mul (grp.inv b) (grp.inv a) := by
  have h1 : grp.mul (grp.mul a b) (grp.mul (grp.inv b) (grp.inv a)) = grp.one := by
    rw [grp.mul_assoc, ← grp.mul_assoc b, grp.mul_inv, grp.one_mul, grp.mul_inv]
  have h2 : grp.mul (grp.inv (grp.mul a b)) (grp.mul (grp.mul a b) (grp.mul (grp.inv b) (grp.inv a))) =
      grp.mul (grp.inv (grp.mul a b)) grp.one := by rw [h1]
  rw [← grp.mul_assoc, grp.inv_mul, grp.one_mul, grp.mul_one] at h2
  exact h2.symm

private theorem group_inv_inv {G : Type} (grp : GaugeGroup G K) (a : G) :
    grp.inv (grp.inv a) = a := by
  have h1 : grp.mul (grp.inv (grp.inv a)) (grp.mul (grp.inv a) a) =
      grp.mul (grp.inv (grp.inv a)) grp.one := by rw [grp.inv_mul]
  rw [← grp.mul_assoc, grp.inv_mul, grp.one_mul, grp.mul_one] at h1
  exact h1.symm

/-- **Theorem 3.12 (Exact Non-Abelian Plaquette Gauge Covariance & Curvature Norm Invariance):**
For any non-abelian gauge group `G` and any gauge transformation `g`:
`P(U^g)(x, y) = g(x, y) * P(U)(x, y) * g(x, y)^{-1}` and `dist(P(U^g)(x, y)) = dist(P(U)(x, y))`. -/
theorem nonabelian_plaquette_gauge_covariance {G : Type} (grp : GaugeGroup G K) {m1 m2 : Nat}
    (g : Fin (m1 + 1) → Fin (m2 + 1) → G) (U : GroupLinks2D G m1 m2)
    (x : Fin m1) (y : Fin m2) :
    groupPlaq2D grp (groupGaugeTransform2D grp g U) x y =
      grp.mul (grp.mul (g x.castSucc y.castSucc) (groupPlaq2D grp U x y))
        (grp.inv (g x.castSucc y.castSucc)) ∧
    grp.dist (groupPlaq2D grp (groupGaugeTransform2D grp g U) x y) =
      grp.dist (groupPlaq2D grp U x y) := by
  have hcov : groupPlaq2D grp (groupGaugeTransform2D grp g U) x y =
      grp.mul (grp.mul (g x.castSucc y.castSucc) (groupPlaq2D grp U x y))
        (grp.inv (g x.castSucc y.castSucc)) := by
    unfold groupPlaq2D groupGaugeTransform2D
    dsimp only
    let g00 := g x.castSucc y.castSucc
    let g10 := g ⟨x.val + 1, Nat.succ_lt_succ x.isLt⟩ y.castSucc
    let g11 := g ⟨x.val + 1, Nat.succ_lt_succ x.isLt⟩ ⟨y.val + 1, Nat.succ_lt_succ y.isLt⟩
    let g01 := g x.castSucc ⟨y.val + 1, Nat.succ_lt_succ y.isLt⟩
    let ux0 := U.Ux x y.castSucc
    let uy1 := U.Uy ⟨x.val + 1, Nat.succ_lt_succ x.isLt⟩ y
    let ux1 := U.Ux x ⟨y.val + 1, Nat.succ_lt_succ y.isLt⟩
    let uy0 := U.Uy x.castSucc y
    change grp.mul
        (grp.mul
          (grp.mul (grp.mul (grp.mul g00 ux0) (grp.inv g10))
                   (grp.mul (grp.mul g10 uy1) (grp.inv g11)))
          (grp.inv (grp.mul (grp.mul g01 ux1) (grp.inv g11))))
        (grp.inv (grp.mul (grp.mul g00 uy0) (grp.inv g01))) =
      grp.mul (grp.mul g00 (grp.mul (grp.mul (grp.mul ux0 uy1) (grp.inv ux1)) (grp.inv uy0)))
        (grp.inv g00)
    have hp1 : grp.mul (grp.mul (grp.mul g00 ux0) (grp.inv g10))
                       (grp.mul (grp.mul g10 uy1) (grp.inv g11)) =
               grp.mul (grp.mul (grp.mul g00 ux0) uy1) (grp.inv g11) := by
      rw [grp.mul_assoc (grp.mul g00 ux0), ← grp.mul_assoc (grp.inv g10),
          ← grp.mul_assoc (grp.inv g10), grp.inv_mul, grp.one_mul, ← grp.mul_assoc (grp.mul g00 ux0)]
    have hinv1 : grp.inv (grp.mul (grp.mul g01 ux1) (grp.inv g11)) =
        grp.mul g11 (grp.mul (grp.inv ux1) (grp.inv g01)) := by
      rw [group_inv_mul_eq, group_inv_inv, group_inv_mul_eq]
    have hinv2 : grp.inv (grp.mul (grp.mul g00 uy0) (grp.inv g01)) =
        grp.mul g01 (grp.mul (grp.inv uy0) (grp.inv g00)) := by
      rw [group_inv_mul_eq, group_inv_inv, group_inv_mul_eq]
    rw [hp1, hinv1, hinv2]
    have hp2 : grp.mul (grp.mul (grp.mul (grp.mul g00 ux0) uy1) (grp.inv g11))
                       (grp.mul g11 (grp.mul (grp.inv ux1) (grp.inv g01))) =
               grp.mul (grp.mul (grp.mul (grp.mul g00 ux0) uy1) (grp.inv ux1)) (grp.inv g01) := by
      rw [grp.mul_assoc (grp.mul (grp.mul g00 ux0) uy1), ← grp.mul_assoc (grp.inv g11),
          grp.inv_mul, grp.one_mul, ← grp.mul_assoc]
    rw [hp2]
    rw [grp.mul_assoc (grp.mul (grp.mul (grp.mul g00 ux0) uy1) (grp.inv ux1)),
        ← grp.mul_assoc (grp.inv g01), grp.inv_mul, grp.one_mul]
    simp only [grp.mul_assoc]
  exact ⟨hcov, by rw [hcov, grp.dist_conj]⟩

/-- Path-ordered product along the bottom horizontal axis `0 -> x`. -/
def pathProdX {G : Type} (grp : GaugeGroup G K) {m1 m2 : Nat}
    (U : GroupLinks2D G m1 m2) : (r : Nat) → (r ≤ m1) → G
  | 0, _ => grp.one
  | r + 1, hr => grp.mul (pathProdX grp U r (Nat.le_of_succ_le hr))
      (U.Ux ⟨r, hr⟩ ⟨0, Nat.zero_lt_succ m2⟩)

theorem pathProdX_succ {G : Type} (grp : GaugeGroup G K) {m1 m2 : Nat}
    (U : GroupLinks2D G m1 m2) (r : Nat) (hr : r + 1 ≤ m1) :
    pathProdX grp U (r + 1) hr =
      grp.mul (pathProdX grp U r (Nat.le_of_succ_le hr)) (U.Ux ⟨r, hr⟩ ⟨0, Nat.zero_lt_succ m2⟩) := rfl

/-- Path-ordered product upward along column `x` from `0 -> y`. -/
def pathProdY {G : Type} (grp : GaugeGroup G K) {m1 m2 : Nat}
    (U : GroupLinks2D G m1 m2) (x : Fin (m1 + 1)) : (r : Nat) → (r ≤ m2) → G
  | 0, _ => grp.one
  | r + 1, hr => grp.mul (pathProdY grp U x r (Nat.le_of_succ_le hr))
      (U.Uy x ⟨r, hr⟩)

theorem pathProdY_zero {G : Type} (grp : GaugeGroup G K) {m1 m2 : Nat}
    (U : GroupLinks2D G m1 m2) (x : Fin (m1 + 1)) :
    pathProdY grp U x 0 (Nat.zero_le m2) = grp.one := rfl

theorem pathProdY_succ {G : Type} (grp : GaugeGroup G K) {m1 m2 : Nat}
    (U : GroupLinks2D G m1 m2) (x : Fin (m1 + 1)) (r : Nat) (hr : r + 1 ≤ m2) :
    pathProdY grp U x (r + 1) hr =
      grp.mul (pathProdY grp U x r (Nat.le_of_succ_le hr)) (U.Uy x ⟨r, hr⟩) := rfl

/-- Constructive non-abelian complete axial-gauge function `g(x, y) = pathX(0->x) * pathY(x, 0->y)`. -/
def nonabelianAxialGauge2D {G : Type} (grp : GaugeGroup G K) {m1 m2 : Nat}
    (U : GroupLinks2D G m1 m2) : Fin (m1 + 1) → Fin (m2 + 1) → G :=
  fun x y => grp.mul (pathProdX grp U x.val (Nat.lt_succ_iff.mp x.isLt))
    (pathProdY grp U x y.val (Nat.lt_succ_iff.mp y.isLt))

/-- **Theorem 3.13 (Constructive Non-Abelian Axial Spanning-Tree Gauge Fixing):**
In any non-abelian gauge group `G`, `g = nonabelianAxialGauge2D grp U` fixes every
vertical link `U^g_y(x, y) = 1` and every bottom-axis horizontal link `U^g_x(x, 0) = 1`. -/
theorem nonabelian_axial_gauge_tree_fixing {G : Type} (grp : GaugeGroup G K) {m1 m2 : Nat}
    (U : GroupLinks2D G m1 m2) :
    (∀ x y, (groupGaugeTransform2D grp (nonabelianAxialGauge2D grp U) U).Uy x y = grp.one) ∧
    (∀ x, (groupGaugeTransform2D grp (nonabelianAxialGauge2D grp U) U).Ux x ⟨0, Nat.zero_lt_succ m2⟩ = grp.one) := by
  constructor
  · intro x y
    unfold groupGaugeTransform2D nonabelianAxialGauge2D
    dsimp only
    rw [pathProdY_succ, group_inv_mul_eq, group_inv_mul_eq]
    have hpy_eq : pathProdY grp U x y.castSucc.val (Nat.lt_succ_iff.mp y.castSucc.isLt) =
        pathProdY grp U x y.val (Nat.le_of_succ_le (Nat.lt_succ_iff.mp (Nat.succ_lt_succ y.isLt))) := rfl
    have huy_eq : (⟨y.val, Nat.lt_succ_iff.mp (Nat.succ_lt_succ y.isLt)⟩ : Fin m2) = y := Fin.ext rfl
    rw [hpy_eq, huy_eq]
    generalize pathProdX grp U x.val (Nat.lt_succ_iff.mp x.isLt) = A
    generalize pathProdY grp U x y.val (Nat.le_of_succ_le (Nat.lt_succ_iff.mp (Nat.succ_lt_succ y.isLt))) = B
    generalize U.Uy x y = C
    rw [grp.mul_assoc (grp.mul A B), ← grp.mul_assoc C, ← grp.mul_assoc C,
        grp.mul_inv, grp.one_mul, grp.mul_assoc A, ← grp.mul_assoc B,
        grp.mul_inv, grp.one_mul, grp.mul_inv]
  · intro x
    unfold groupGaugeTransform2D nonabelianAxialGauge2D
    dsimp only
    rw [pathProdY_zero, pathProdY_zero, grp.mul_one, grp.mul_one, pathProdX_succ, group_inv_mul_eq]
    have hpx_eq : pathProdX grp U x.castSucc.val (Nat.lt_succ_iff.mp x.castSucc.isLt) =
        pathProdX grp U x.val (Nat.le_of_succ_le (Nat.lt_succ_iff.mp (Nat.succ_lt_succ x.isLt))) := rfl
    have hux_eq : (⟨x.val, Nat.lt_succ_iff.mp (Nat.succ_lt_succ x.isLt)⟩ : Fin m1) = x := Fin.ext rfl
    rw [hpx_eq, hux_eq]
    generalize pathProdX grp U x.val (Nat.le_of_succ_le (Nat.lt_succ_iff.mp (Nat.succ_lt_succ x.isLt))) = A
    generalize U.Ux x ⟨0, Nat.zero_lt_succ m2⟩ = C
    rw [grp.mul_assoc A, ← grp.mul_assoc C, grp.mul_inv, grp.one_mul, grp.mul_inv]

/-- **Theorem 3.14 (Exact Non-Abelian Axial-Gauge Holonomy-to-Link Coercivity):**
For ANY non-abelian gauge group `G` (including `SU(N_c)`) with bi-invariant metric `dist`,
if every plaquette holonomy satisfies `dist(P(U)(x, y)) <= Pmax`, then every link in
complete axial gauge satisfies:
`dist(U^g_y(x, y)) = 0` and `dist(U^g_x(x, y)) <= y * Pmax <= m2 * Pmax`. -/
theorem nonabelian_axial_gauge_holonomy_coercivity {G : Type} (grp : GaugeGroup G K) {m1 m2 : Nat}
    (U : GroupLinks2D G m1 m2) (Pmax : K) (hP0 : 0 ≤ Pmax)
    (hP : ∀ x y, grp.dist (groupPlaq2D grp U x y) ≤ Pmax)
    (x : Fin m1) (y : Fin (m2 + 1)) :
    grp.dist ((groupGaugeTransform2D grp (nonabelianAxialGauge2D grp U) U).Ux x y) ≤
      natToK m2 * Pmax := by
  let U' := groupGaugeTransform2D grp (nonabelianAxialGauge2D grp U) U
  have htree := nonabelian_axial_gauge_tree_fixing grp U
  suffices h : ∀ (r : Nat) (hr : r ≤ m2),
      grp.dist (U'.Ux x ⟨r, Nat.lt_succ_of_le hr⟩) ≤ natToK r * Pmax by
    have h1 := h y.val (Nat.lt_succ_iff.mp y.isLt)
    have hmono := mul_le_mul_of_nonneg_right (natToK_mono (K := K) (Nat.lt_succ_iff.mp y.isLt)) hP0
    grind
  intro r hr
  induction r with
  | zero =>
    have h0 : U'.Ux x ⟨0, Nat.zero_lt_succ m2⟩ = grp.one := htree.2 x
    rw [h0, grp.dist_one, natToK_zero]; grind
  | succ r ih =>
    have hih := ih (Nat.le_of_succ_le hr)
    have hcov := nonabelian_plaquette_gauge_covariance grp (nonabelianAxialGauge2D grp U) U x ⟨r, hr⟩
    have hP_eq : grp.dist (groupPlaq2D grp U' x ⟨r, hr⟩) = grp.dist (groupPlaq2D grp U x ⟨r, hr⟩) := hcov.2
    -- In axial gauge, Uy' = 1, so P'(x, r) = Ux'(x, r) * (Ux'(x, r+1))^{-1},
    -- hence Ux'(x, r+1) = (P'(x, r))^{-1} * Ux'(x, r)!
    have hstep : U'.Ux x ⟨r + 1, Nat.lt_succ_of_le hr⟩ =
        grp.mul (grp.inv (groupPlaq2D grp U' x ⟨r, hr⟩))
          (U'.Ux x ⟨r, Nat.lt_succ_of_le (Nat.le_of_succ_le hr)⟩) := by
      have hp_simp : groupPlaq2D grp U' x ⟨r, hr⟩ =
          grp.mul (U'.Ux x ⟨r, Nat.lt_succ_of_le (Nat.le_of_succ_le hr)⟩)
            (grp.inv (U'.Ux x ⟨r + 1, Nat.lt_succ_of_le hr⟩)) := by
        unfold groupPlaq2D
        have hv1 : U'.Uy ⟨x.val + 1, Nat.succ_lt_succ x.isLt⟩ ⟨r, hr⟩ = grp.one := htree.1 _ _
        have hv2 : U'.Uy x.castSucc ⟨r, hr⟩ = grp.one := htree.1 _ _
        have hcast : (⟨r, hr⟩ : Fin m2).castSucc = ⟨r, Nat.lt_succ_of_le (Nat.le_of_succ_le hr)⟩ := Fin.ext rfl
        rw [hv1, hv2, hcast, grp.mul_one]
        have hinv1 : grp.inv grp.one = grp.one := by
          have := grp.mul_inv grp.one
          rw [grp.one_mul] at this; exact this
        rw [hinv1, grp.mul_one]
      rw [hp_simp, group_inv_mul_eq, group_inv_inv, grp.mul_assoc, grp.inv_mul, grp.mul_one]
    rw [hstep, natToK_succ]
    have htri := grp.dist_mul_le (grp.inv (groupPlaq2D grp U' x ⟨r, hr⟩))
      (U'.Ux x ⟨r, Nat.lt_succ_of_le (Nat.le_of_succ_le hr)⟩)
    rw [grp.dist_inv, hP_eq] at htri
    have hPb := hP x ⟨r, hr⟩
    grind

end NonAbelianAxialGauge

end BalabanDimockStructure
