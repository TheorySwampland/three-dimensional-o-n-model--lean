module

public import ONModel3D.StatisticalMechanics.Stiffness.Isotropy.Symbol
public import ONModel3D.StatisticalMechanics.Stiffness.Ward.Section
public import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! The lattice basis adapted to a diagonal plane shears the dual cube. After
reduction modulo the period this map preserves the integral of every bounded
measurable function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy

open MeasureTheory Set Real Ward

/-- The representative of an angle in the period interval. -/
def wrap (t : ℝ) : ℝ := toIcoMod Real.two_pi_pos (-π) t

theorem wrap_mem (t : ℝ) : wrap t ∈ Ico (-π) π := by
  have := toIcoMod_mem_Ico Real.two_pi_pos (-π) t
  rwa [show -π + 2 * π = π by ring] at this

theorem wrap_of_mem {t : ℝ} (ht : t ∈ Ico (-π) π) : wrap t = t :=
  (toIcoMod_eq_self _).mpr (by rwa [show -π + 2 * π = π by ring])

theorem wrap_periodic : Function.Periodic wrap (2 * π) := toIcoMod_periodic _ _

theorem exists_wrap (t : ℝ) : ∃ n : ℤ, wrap t = t - n * (2 * π) :=
  ⟨toIcoDiv Real.two_pi_pos (-π) t, by
    have := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos (-π) t
    rw [zsmul_eq_mul] at this
    unfold wrap
    linarith⟩

theorem measurable_wrap : Measurable wrap := by
  have : wrap = fun t => -π + Int.fract ((t - -π) / (2 * π)) * (2 * π) :=
    funext fun t => toIcoMod_eq_add_fract_mul _ _ _
  rw [this]
  exact measurable_const.add ((measurable_fract.comp
    ((measurable_id.sub_const _).div_const _)).mul_const _)

theorem continuousAt_wrap {t : ℝ} (ht : wrap t ≠ -π) : ContinuousAt wrap t := by
  exact continuousAt_toIcoMod Real.two_pi_pos (-π) fun h => ht
    ((AddCommGroup.modEq_iff_toIcoMod_eq_left Real.two_pi_pos).mp h.symm)

/-- A shifted angle ranges over the whole period. -/
theorem integral_wrap {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E) (c : ℝ) :
    (∫ t in Icc (-π) π, g (wrap (t + c))) = ∫ t in Icc (-π) π, g t := by
  have hp : Function.Periodic (fun t => g (wrap t)) (2 * π) := fun t => by
    dsimp only
    rw [wrap_periodic]
  have h := hp.intervalIntegral_add_eq (-π + c) (-π)
  rw [show -π + c + 2 * π = π + c by ring, show -π + 2 * π = π by ring] at h
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [pi_pos]),
    intervalIntegral.integral_comp_add_right (fun t => g (wrap t)), h,
    intervalIntegral.integral_of_le (by linarith [pi_pos]), ← integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ico, integral_Icc_eq_integral_Ico]
  exact setIntegral_congr_fun measurableSet_Ico fun t ht => by rw [wrap_of_mem ht]

/-- Momentum components for the lattice basis `e₀, e₀ + e₁, e₂`. -/
def shear (k : Momentum) : Momentum := ![k 0, wrap (k 1 - k 0), k 2]

theorem measurable_shear : Measurable shear := by
  refine Measurable.of_eval fun i => ?_
  fin_cases i
  · exact measurable_pi_apply 0
  · exact measurable_wrap.comp ((measurable_pi_apply 1).sub (measurable_pi_apply 0))
  · exact measurable_pi_apply 2

theorem integrable_bounded {G : Momentum → ℂ} (hm : Measurable G) {C : ℝ} (hC : ∀ k, ‖G k‖ ≤ C) :
    IntegrableOn G zone :=
  Measure.integrableOn_of_bounded (M := C) (isCompact_Icc : IsCompact zone).measure_lt_top.ne
    hm.aestronglyMeasurable (.of_forall hC)

theorem integral_shear {G : Momentum → ℂ} (hm : Measurable G) {C : ℝ} (hC : ∀ k, ‖G k‖ ≤ C) :
    (∫ k in zone, G (shear k)) = ∫ k in zone, G k := by
  have hε : ∀ i, (fun _ : Fin 3 => (1:ℝ)) i = 1 ∨ (fun _ : Fin 3 => (1:ℝ)) i = -1 := fun _ => .inl rfl
  have hc : Measurable (turnMap (Equiv.swap 0 1) fun _ => 1) := continuous_turnMap.measurable
  have hs {H : Momentum → ℂ} (hm : Measurable H) (hC : ∀ k, ‖H k‖ ≤ C) :
      (∫ k in zone, H k) = ∫ p in cube 2, ∫ t in Icc (-π) π, H ![p 0, t, p 1] := by
    rw [← @integral_turn (Equiv.swap 0 1) _ hε H]
    refine (slice_integral (G := fun k => H (turnMap (Equiv.swap 0 1) (fun _ => 1) k))
      (integrable_bounded (hm.comp hc) fun k => hC _)).2.trans ?_
    refine integral_congr_ae (.of_forall fun p => integral_congr_ae (.of_forall fun t => ?_))
    dsimp only
    congr 1
    funext i
    fin_cases i <;> simp [turnMap]
    · exact congrArg _ (show Equiv.swap (0 : Fin 3) 1 2 = 2 from rfl) |>.trans rfl
  refine (hs (hm.comp measurable_shear) fun k => hC _).trans (Eq.trans ?_ (hs hm hC).symm)
  refine integral_congr_ae (.of_forall fun p => ?_)
  exact integral_wrap (fun t => G ![p 0, t, p 1]) (-p 0)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy
end
