module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cone.Image
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A bounded preimage two steps back controls the continuity of
the preimage one step back by the Hilbert interpolation inequality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cone.Probe

open Filter Set
open Real (exp log)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation expect expect_apply anti)
open UniqueCFT.Geometry.Wedge (Flow Motion conjugate mem_conjugate conjugate_commutant)
open Thermal.Dose.Transport.Physical (Heats radial)
open scoped Topology InnerProductSpace Real

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {A D : VonNeumannAlgebra H} {P : Set H}
    {Ω x y z : H} {J C : Conjugation H} {l : Flow (Motion H)}
    {p : ℝ → H →L[ℂ] H} {r t K B d ε : ℝ} {N : ℕ}

local notation "D₀" => radial J l p

omit [CompleteSpace H] in
theorem difference (h : Heats J l p) (hr : r ∈ Ioc (0:ℝ) 1)
    (hx : x ∈ range (D₀ (r*r))) (hy : y ∈ range (D₀ (r*r)))
    (hb : ‖inverse J l p (r*r) x‖ ≤ B) (hc : ‖inverse J l p (r*r) y‖ ≤ B) :
    ‖inverse J l p r x - inverse J l p r y‖ ≤ Real.sqrt ((B+B)*‖x-y‖) := by
  apply Real.le_sqrt_of_sq_le
  rw [← (Cone.interval h hr hr hx).2,← (Cone.interval h hr hr hy).2,← map_sub]
  refine (Cone.middle (h.radial_symmetric hr) _).trans ?_
  rw [h.radial_mul hr hr,map_sub,forward hx,forward hy]
  exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add hb hc)) (norm_nonneg _)

omit [CompleteSpace H] in
theorem continuity (h : Heats J l p) (hr : r ∈ Ioc (0:ℝ) 1) {T : Set ℝ}
    {f : ℝ → H} (hf : ContinuousOn f T)
    (he : ∀ t ∈ T, f t ∈ range (D₀ (r*r)) ∧ ‖inverse J l p (r*r) (f t)‖ ≤ B) :
    ContinuousOn (fun t => inverse J l p r (f t)) T := by
  intro a ha
  apply tendsto_sub_nhds_zero_iff.mp
  have ht : Tendsto (fun t => Real.sqrt ((B+B)*‖f t-f a‖)) (𝓝[T] a) (𝓝 0) := by
    simpa only [norm_zero,mul_zero,Real.sqrt_zero] using
      (((tendsto_sub_nhds_zero_iff.mpr (hf a ha)).norm.const_mul (B+B)).sqrt)
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [self_mem_nhdsWithin] with t ht'
  exact difference h hr (he t ht').1 (he a ha).1 (he t ht').2 (he a ha).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cone.Probe
end
