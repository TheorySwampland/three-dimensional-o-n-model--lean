module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Multiple
import Mathlib.Tactic.Abel

/-! Two opposite cubes may have different internal displacements.
Reflect each pair at the separating plane, apply the four-center
estimate at its own displacement, and take the geometric mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole

open MeasureTheory StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (Normal exists_dist_eq_coord coord_le_dist)
open Label (Far)
open scoped ComplexConjugate

variable {β : ℝ} [IsBoundaryPhase β]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {r : ℕ} {x u : Site}

private def observable (x u : Site) (σ : SpinConfiguration 2) : ℂ :=
  (((XY.point (σ x) / XY.point (σ u))^2 : Circle) : ℂ)

private theorem continuous_obs (x u : Site) : Continuous (observable x u) :=
  continuous_subtypeVal.comp (((XY.point.continuous.comp (continuous_apply x)).div'
    (XY.point.continuous.comp (continuous_apply u))).pow 2)

private theorem local_obs (x u : Site) (σ τ : SpinConfiguration 2)
    (h : Set.EqOn σ τ {x,u}) : observable x u σ = observable x u τ := by
  rw [observable, observable, h (by simp : x ∈ ({x,u} : Set Site)),
    h (by simp : u ∈ ({x,u} : Set Site))]

private theorem reading_obs (ν : ProbabilityMeasure (SpinConfiguration 2)) (x u v y : Site) :
    realPair ν (observable x u) (observable v y) = doublePair ν x y u v := by
  apply integral_congr_ae
  filter_upwards with σ
  rw [observable,observable,← Circle.coe_inv_eq_conj,← Circle.coe_mul]
  change XY.re _ = XY.re _
  congr 1
  apply Additive.ofMul.injective
  simp only [ofMul_mul,ofMul_inv,ofMul_pow,ofMul_div]
  abel

private abbrev T := (Normal.axis 0).mirror 0

private theorem far_mirror
    (h : ((r:ℤ) ≤ -x 0 ∧ (r:ℤ) ≤ -u 0) ∨ ((r:ℤ) ≤ x 0 ∧ (r:ℤ) ≤ u 0)) :
    Far r x (T u) := by
  refine le_trans ?_ (coord_le_dist x (T u) 0)
  have ht : T u 0 = -u 0 := by simp [T]; omega
  rw [ht,← Int.cast_sub,← Int.cast_abs]
  have hi : (r:ℤ) ≤ |x 0 - -u 0| := by rw [le_abs]; omega
  exact_mod_cast hi

private theorem spread (hr : (r:ℝ) = dist x u)
    (h : ((r:ℤ) ≤ -x 0 ∧ (r:ℤ) ≤ -u 0) ∨ ((r:ℤ) ≤ x 0 ∧ (r:ℤ) ≤ u 0)) :
    [x,T u,u,T x].Pairwise (Far r) := by
  have hx : Far r x u := hr.le
  have ht : Far r (T u) (T x) := by
    unfold Far
    rw [((Normal.axis 0).mirror_isometry 0).dist_eq, dist_comm, ← hr]
  have ha := far_mirror h
  have hb := far_mirror (r := r) (x := x) (u := x) (by omega)
  have hc := far_mirror (r := r) (x := u) (u := u) (by omega)
  have hd := far_mirror (r := r) (x := u) (u := x) (by omega)
  generalize T u = a, T x = b at *
  simp [List.pairwise_cons,ha,hb,hc.symm,hd,hx,ht]

private theorem dist_coord (hr : (r:ℝ) = dist x u) {k : ℤ}
    (h : ∀ i, |x i - u i| < k) : (r:ℤ) ≤ k := by
  obtain ⟨i,hi⟩ := exists_dist_eq_coord x u
  rw [hi,← Int.cast_sub,← Int.cast_abs] at hr
  have he : (r:ℤ) = |x i - u i| := by exact_mod_cast hr
  exact he.trans_le (h i).le

theorem across_bound (hν : IsFreeBoundaryState β ν) : Charge.AcrossBound ν := by
  obtain ⟨C,hC,h⟩ := four_double_le hν
  refine ⟨C,hC,?_⟩
  intro m R D E hs x hx u hu y hy v hv r s hr ht
  have hx' := dist_coord hr (hs.diam_left x hx u hu).2
  have hu' := dist_coord (hr.trans (dist_comm _ _)) (hs.diam_left u hu x hx).2
  have hy' := dist_coord ht (hs.diam_right y hy v hv).2
  have hv' := dist_coord (ht.trans (dist_comm _ _)) (hs.diam_right v hv y hy).2
  have hL : ({x,u} : Set Site) ⊆ {z | 2*z 0 ≤ 0} := by
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    change 2*z 0 ≤ 0
    rcases hz with rfl|rfl <;> omega
  have hR : ({v,y} : Set Site) ⊆ {z | 0 ≤ 2*z 0} := by
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    change 0 ≤ 2*z 0
    rcases hz with rfl|rfl <;> omega
  have hl : mirrorPair ν 0 0 (observable x u) ≤ C * harmonic ν r ^ 2 := by
    change realPair ν (observable x u) (observable (T x) (T u)) ≤ _
    rw [reading_obs]
    exact h _ _ _ _ _ (spread hr (.inl ⟨hx',hu'⟩))
  have hh : mirrorPair ν 0 0 (observable v y) ≤ C * harmonic ν s ^ 2 := by
    change realPair ν (observable v y) (observable (T v) (T y)) ≤ _
    rw [reading_obs]
    exact h _ _ _ _ _ (spread (ht.trans (dist_comm _ _)) (.inr ⟨hv',hy'⟩))
  have hp := mirrorPair_nonneg_right hν 0 (Set.finite_singleton y |>.insert v) hR
    (continuous_obs v y) (local_obs v y)
  have ha := reflection_sq_le hν 0 (le_refl (0:ℤ)) (Set.finite_singleton u |>.insert x) hL
    (Set.finite_singleton y |>.insert v) hR (continuous_obs x u) (local_obs x u)
    (continuous_obs v y) (local_obs v y)
  rw [reading_obs] at ha
  change doublePair ν x y u v ≤ C * harmonic ν r * harmonic ν s
  have hb := harmonic_pos hν r
  have hd := harmonic_pos hν s
  apply le_of_sq_le_sq _ (by positivity)
  exact (ha.trans (mul_le_mul hl hh hp (by positivity))).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole
end
