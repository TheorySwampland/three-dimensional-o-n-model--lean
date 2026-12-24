module

public import ONModel3D.StatisticalMechanics.Stiffness.Plane.Limit
public import ONModel3D.StatisticalMechanics.Stiffness.Generator.Planar
public import ONModel3D.StatisticalMechanics.Stiffness.Ward.Current
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.UniqueMagnetization

/-! In the planar model the absolute sum of the longitudinal twist kernel
over a plane at distance `t` is at most `β` times the two-point function at
distance `2 * t` along the normal of the plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness

open MeasureTheory PhaseDiagram
open scoped InnerProductSpace

variable {β : ℝ} {e f : Spin 2}

namespace PlaneSum

theorem inner_rotation (h : ⟪e.val, f.val⟫_ℝ = 0) : ∃ c : ℝ, c * c = 1 ∧ ∀ s s' : Spin 2,
    ⟪planeRotation e f s.val, s'.val⟫_ℝ = c * XY.im (XY.point s' / XY.point s) := by
  have hs (a : Fin (2 : ℕ+)) : a = 0 ∨ a = 1 := by
    have := a.isLt
    change a.val < 2 at this
    simp only [Fin.ext_iff]
    change a.val = 0 ∨ a.val = 1
    omega
  have h01 : (0 : Fin (2 : ℕ+)) ≠ 1 := by decide
  obtain ⟨c, hc, he⟩ := Generator.planeRotation_eq h01 hs e f h
  refine ⟨c, hc, fun s s' => ?_⟩
  have hr (s : Spin 2) : ((XY.point s : Circle) : ℂ) = (s.val 0 : ℂ) + (s.val 1 : ℂ) * Complex.I :=
    rfl
  have h0 : basicRotation 0 1 s.val 0 = -s.val 1 := by
    rw [Generator.basicRotation_apply]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Generator.axis, PiLp.single_apply]
    rw [ite_eq_right h01, ite_eq_left trivial]
    ring
  have h1 : basicRotation 0 1 s.val 1 = s.val 0 := by
    rw [Generator.basicRotation_apply]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Generator.axis, PiLp.single_apply]
    rw [ite_eq_left trivial, ite_eq_right h01.symm]
    ring
  rw [he, smul_apply, real_inner_smul_left, Generator.inner_plane h01 hs, h0, h1, XY.im,
    div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj, hr, hr]
  refine congrArg (c * ·) ?_
  simp
  ring

theorem integral_currents_sine (h : ⟪e.val, f.val⟫_ℝ = 0) (i : Fin 3) (u z : Site)
    (ν : ProbabilityMeasure (SpinConfiguration 2)) :
    (∫ σ, current β (planeRotation e f) i u σ * current β (planeRotation e f) i z σ
      ∂ν.toMeasure) =
      -(β * (β * ∫ σ, sine z (z + Pi.single i 1) σ * sine (u + Pi.single i 1) u σ
        ∂ν.toMeasure)) := by
  obtain ⟨c, hc, he⟩ := inner_rotation h
  rw [← integral_const_mul, ← integral_const_mul, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  have hn : sine z (z + Pi.single i 1) σ =
      -XY.im (XY.point (σ (z + Pi.single i 1)) / XY.point (σ z)) := by
    rw [sine, ← inv_div, XY.im, Circle.coe_inv_eq_conj, Complex.conj_im]
    rfl
  dsimp only
  rw [current, current, he, he, hn, sine]
  linear_combination (β * β * XY.im (XY.point (σ (u + Pi.single i 1)) / XY.point (σ u)) *
    XY.im (XY.point (σ (z + Pi.single i 1)) / XY.point (σ z))) * hc

/-- Outside the origin the twist kernel has no contact term. -/
theorem abs_twist_free (hβ : 0 ≤ β) (h : ⟪e.val, f.val⟫_ℝ = 0) (i : Fin 3) {t : ℤ}
    (ht : 1 ≤ t) {z : Site} (hz : z i = 0) :
    |twist β (XY.freeState β) (planeRotation e f) (planeRotation e f) i i
      (Pi.single i t + z)| = β * (β * |∫ σ, sine z (z + Pi.single i 1) σ *
        sine (Pi.single i (1 - t)) (Pi.single i (-t)) σ ∂(XY.freeState β).toMeasure|) := by
  have hx : (Pi.single i t + z : Site) ≠ 0 := fun h => by
    have := congrFun h i
    rw [Pi.add_apply, Pi.single_eq_same, hz, Pi.zero_apply] at this
    omega
  have hv : (Pi.single i (-t) + Pi.single i 1 : Site) = Pi.single i (1 - t) := by
    rw [← Pi.single_add, neg_add_eq_sub]
  have hd : z - Pi.single i (-t) = Pi.single i t + z := by
    rw [Pi.single_neg, sub_neg_eq_add, add_comm]
  rw [Ward.twist_eq, ite_eq_right (fun h => hx h.2), zero_sub, abs_neg, ← hd,
    ← Ward.integral_currents (XY.freeState_stationary hβ), integral_currents_sine h, abs_neg,
    abs_mul, abs_mul, abs_of_nonneg hβ, hv]

theorem sum_twist_free (hβ : 0 ≤ β) (h : ⟪e.val, f.val⟫_ℝ = 0) (i : Fin 3) {t : ℤ}
    (ht : 1 ≤ t) {S : Finset Site} (hS : ∀ z ∈ S, z i = 0) :
    ∑ z ∈ S, |twist β (XY.freeState β) (planeRotation e f) (planeRotation e f) i i
      (Pi.single i t + z)| ≤ β * spinTwoPoint (XY.freeState β) (Pi.single i (2 * t)) := by
  rw [Finset.sum_congr rfl fun z hz => abs_twist_free hβ h i ht (hS z hz), ← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (free_bound hβ i hS (by rw [Pi.single_eq_same]; omega)
    (by rw [Pi.single_eq_same]; omega)) hβ).trans_eq ?_
  refine congrArg (fun x => β * spinTwoPoint (XY.freeState β) x) ?_
  rw [fold_mirror]
  funext j
  by_cases hj : j = i
  · subst j
    simp
    ring
  · simp [hj]

end PlaneSum

/-- The plane inequality for every coordinate normal. It holds in every
homogeneous Gibbs state, at zero magnetization as well as in ordered states. -/
theorem plane_twist_le (hβ : 0 < β) {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsTranslationInvariant ν) (hg : IsGibbsState β ν) (h : ⟪e.val, f.val⟫_ℝ = 0)
    (i : Fin 3) {t : ℤ} (ht : 1 ≤ t) :
    Summable (fun z : {z : Site // z i = 0} =>
      |twist β ν (planeRotation e f) (planeRotation e f) i i (Pi.single i t + z.val)|) ∧
    ∑' z : {z : Site // z i = 0},
      |twist β ν (planeRotation e f) (planeRotation e f) i i (Pi.single i t + z.val)| ≤
        β * ∫ σ, ⟪(σ 0).val, (σ (Pi.single i (2 * t))).val⟫_ℝ ∂ν.toMeasure := by
  have hs : spinTwoPoint (XY.freeState β) (Pi.single i (2 * t)) =
      ∫ σ, ⟪(σ 0).val, (σ (Pi.single i (2 * t))).val⟫_ℝ ∂ν.toMeasure := by
    rw [Generator.free_eq_orbit_average hβ hν hg, XY.Current.spinTwoPoint_average]
    rfl
  have hb (S : Finset {z : Site // z i = 0}) :
      ∑ z ∈ S, |twist β ν (planeRotation e f) (planeRotation e f) i i (Pi.single i t + z.val)| ≤
        β * ∫ σ, ⟪(σ 0).val, (σ (Pi.single i (2 * t))).val⟫_ℝ ∂ν.toMeasure := by
    have hm := PlaneSum.sum_twist_free hβ.le h i ht
      (S := S.map (Function.Embedding.subtype _)) fun z hz => by
        obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hz
        exact w.property
    rw [Finset.sum_map, hs] at hm
    simpa only [Generator.twist_free hβ hν hg h, Function.Embedding.subtype_apply] using hm
  have hn := summable_of_sum_le (fun z => abs_nonneg _) hb
  exact ⟨hn, hn.tsum_le_of_sum_le hb⟩

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness
end
