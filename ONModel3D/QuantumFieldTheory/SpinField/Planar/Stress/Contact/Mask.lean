module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Cutoff
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A radial exclusion at dyadic scales, common to the lattice, point splitting
and the Ward test. Each unordered pair contributes precisely one factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

/-- Zero for squared distance at most 4⁻ʲ, one from twice that distance
on the squared scale. Dependence on the square makes the cutoff smooth. -/
def radialCut (j : ℕ) (v : Point 2) : ℝ :=
  Real.smoothTransition (((2 : ℝ) ^ j) ^ 2 * radius v ^ 2 - 1)

/-- Product over unordered pairs, including the empty and singleton cases. -/
def pairMask : (n : ℕ) → ℕ → Config 2 n → ℝ
  | 0, _, _ => 1
  | n + 1, j, v =>
      (∏ i : Fin n, radialCut j (v 0 - v i.succ)) * pairMask n j (Fin.tail v)

/-- Mask for one stress center and n magnetic centers. -/
def collisionMask (n j : ℕ) (v : Config 2 (n+1)) : ℝ := pairMask (n+1) j v

theorem collisionMask_cons (n j : ℕ) (x : Point 2) (y : Config 2 n) :
    collisionMask n j (Fin.cons x y) = (∏ i, radialCut j (x - y i)) * pairMask n j y := by
  rw [collisionMask, pairMask, Fin.tail_cons]
  simp only [Fin.cons_zero, Fin.cons_succ]

theorem radialCut_smooth (j : ℕ) : ContDiff ℝ ∞ (radialCut j) := by
  have hs : ContDiff ℝ ∞ (fun v : Point 2 => radius v ^ 2) := by
    simp only [Geometry.radius_sq, dotProduct]
    fun_prop
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.mul hs).sub contDiff_const)

theorem pairMask_smooth (n j : ℕ) : ContDiff ℝ ∞ (pairMask n j) := by
  induction n with
  | zero => exact contDiff_const
  | succ n ih =>
    have ht : ContDiff ℝ ∞ (fun v : Config 2 (n+1) => (Fin.tail v : Config 2 n)) :=
      contDiff_pi.mpr fun i => contDiff_apply ℝ _ i.succ
    change ContDiff ℝ ∞ (fun v : Config 2 (n+1) =>
      (∏ i : Fin n, radialCut j (v 0 - v i.succ)) * pairMask n j (Fin.tail v))
    exact (contDiff_prod fun i _ =>
      (radialCut_smooth j).comp ((contDiff_apply ℝ _ 0).sub (contDiff_apply ℝ _ i.succ))).mul
        (ih.comp ht)

theorem collisionMask_first (n j : ℕ) (y : Config 2 n) :
    ContDiff ℝ ∞ (fun x : Point 2 => collisionMask n j (Fin.cons x y)) := by
  simp only [collisionMask_cons]
  refine (contDiff_prod fun i _ => ?_).mul contDiff_const
  exact (radialCut_smooth j).comp (contDiff_id.sub contDiff_const)

private theorem pairMask_lower {n j : ℕ} {v : Config 2 n} (h : pairMask n j v ≠ 0) :
    ∀ i k, i < k → 1 < ((2 : ℝ) ^ j) ^ 2 * radius (v i - v k) ^ 2 := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    rw [pairMask] at h
    obtain ⟨hp, ht⟩ := mul_ne_zero_iff.mp h
    intro i k
    cases k using Fin.cases with
    | zero => exact fun hi => (Fin.not_lt_zero i hi).elim
    | succ k =>
      cases i using Fin.cases with
      | zero =>
        intro _
        have hn := Finset.prod_ne_zero_iff.mp hp k (Finset.mem_univ _)
        exact lt_of_not_ge fun hh => hn (Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hh))
      | succ i =>
        intro hi
        exact ih ht i k (Fin.succ_lt_succ_iff.mp hi)

theorem pairMask_separation {n j : ℕ} {v : Config 2 n} (h : v ∈ tsupport (pairMask n j))
    (i k : Fin n) (hik : i < k) :
    1 ≤ ((2 : ℝ) ^ j) ^ 2 * radius (v i - v k) ^ 2 := by
  have hc : IsClosed {w : Config 2 n |
      1 ≤ ((2 : ℝ) ^ j) ^ 2 * radius (w i - w k) ^ 2} :=
    isClosed_le continuous_const (continuous_const.mul
      ((Geometry.continuous_radius.comp ((continuous_apply i).sub (continuous_apply k))).pow 2))
  exact closure_minimal (fun _ hw => (pairMask_lower (Function.mem_support.mp hw) i k hik).le)
    hc h

theorem collisionMask_cuts (n : ℕ) : CutsCollision (collisionMask n) := by
  intro j
  refine ⟨(pairMask_smooth (n+1) j).continuous, ?_⟩
  intro v hv
  have h (i k : Fin (n+1)) (hik : i < k) : v i ≠ v k := by
    intro he
    have hs := pairMask_separation (n := n+1) (j := j) hv i k hik
    simp [he, radius] at hs
    exact (not_le_of_gt zero_lt_one) hs
  intro i k he
  exact le_antisymm (not_lt.mp fun hk => h k i hk he.symm)
    (not_lt.mp fun hi => h i k hi he)

theorem pairMask_mem_Icc (n j : ℕ) (v : Config 2 n) : pairMask n j v ∈ Set.Icc (0 : ℝ) 1 := by
  induction n with
  | zero => simp [pairMask]
  | succ n ih =>
    rw [pairMask]
    have hp : 0 ≤ ∏ i : Fin n, radialCut j (v 0 - v i.succ) :=
      Finset.prod_nonneg fun _ _ => Real.smoothTransition.nonneg _
    have hq : ∏ i : Fin n, radialCut j (v 0 - v i.succ) ≤ 1 := by
      simpa only [Finset.prod_const_one] using
        (Finset.prod_le_prod₀ (s := Finset.univ) (f := fun i : Fin n =>
          radialCut j (v 0 - v i.succ)) (g := fun _ => (1 : ℝ))
          (fun _ _ => Real.smoothTransition.nonneg _) (fun _ _ => Real.smoothTransition.le_one _))
    exact ⟨mul_nonneg hp (ih _).1, (mul_le_of_le_one_right hp (ih _).2).trans hq⟩

theorem radialCut_eventually_one {v : Point 2} (hv : v ≠ 0) :
    ∀ᶠ j in atTop, radialCut j v = 1 := by
  have h := (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 ^ 2 by norm_num))
    |>.atTop_mul_const (sq_pos_of_pos (Geometry.radius_pos hv))
  filter_upwards [h.eventually (eventually_ge_atTop 2)] with j hj
  apply Real.smoothTransition.one_of_one_le
  rw [← pow_mul, Nat.mul_comm j, pow_mul]
  exact le_sub_iff_add_le.mpr (by simpa only [one_add_one_eq_two] using hj)

/-- Every distinct configuration eventually sees the full integrand.
This does not assert integrability at coinciding points. -/
theorem pairMask_eventually_one {n : ℕ} {v : Config 2 n} (hv : Function.Injective v) :
    ∀ᶠ j in atTop, pairMask n j v = 1 := by
  induction n with
  | zero => exact Eventually.of_forall fun _ => rfl
  | succ n ih =>
    have h (i : Fin n) : v 0 - v i.succ ≠ 0 :=
      sub_ne_zero.mpr (hv.ne (Fin.succ_ne_zero i).symm)
    have ht : Function.Injective (Fin.tail v) := hv.comp (Fin.succ_injective n)
    filter_upwards [eventually_all.mpr (fun i => radialCut_eventually_one (h i)),
      ih ht] with j hj hj'
    rw [pairMask, hj', mul_one]
    exact Finset.prod_eq_one fun i _ => hj i


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
