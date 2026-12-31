module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Both
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Hinge.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Chord.Price
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the pointwise axial reserve only to remove the iterated
remainder. The constant in the resulting hemisphere price comes
from the transverse openings alone. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit

open Set Real Filter MeasureTheory NonGaussian Loop.Time StatisticalMechanics
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {G : Ground H} {ξ : ℝ → H} {F : ℝ → ℝ} {Δ : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {t : ℕ → ℝ} {V : Filter Light.Index}
    {U : Ultrafilter ℕ} [V.NeBot]

local notation "𝓜" => planeNet G.net

theorem uniform (q : Lower.Source G t V) (v : ∀ T, Vacuum (ξ T)) (hr : Corner.Rotations G ξ)
    (hg : Disk.Great G ξ) (ha : Disk.Rotation.Axial G ξ) (hl : Disk.Rotation.Line G ξ)
    (hc : Corner.Circles G)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Tendsto t U atTop) (hV : V ≤ Light.mesh U)
    (hb : ∃ B, 1 ≤ B ∧ Strong.Hinge.AxialBound G (1/200) B)
    (hp : ∀ T : ℝ, 1 ≤ T → Prepares (𝓜 (Metric.ball 0 1)) G.vacuum (ξ T) (diskCost Δ 1 * T^4))
    (hu : Pivot.Transverse G ξ F Δ)
    (hs : ∀ T C, 0 < C → Pivot.Uniform (ξ T) 𝓜 C →
      ∀ {l s : ℝ}, Scale l s → RingCost (ξ T) 𝓜 l s C) :
    Uniform G ξ F Δ := by
  obtain ⟨B,hB,hh⟩ := hb
  obtain ⟨C,hC,h⟩ := hu
  refine ⟨limit,fraction,3*(4*10^70*C),by norm_num [limit],fraction_pos,by positivity,
    fun τ hτ => ?_⟩
  filter_upwards [h τ hτ,eventually_ge_atTop (1:ℝ)] with T hT ht'
  intro m b
  have hm : 0 < m := Real.rpow_pos_of_pos (zero_lt_one.trans_le ht') _
  have hb : 0 < b := Real.rpow_pos_of_pos hm _
  have hC' : 0 < C*(m*b)^36 := by positivity
  have hd := Read.slit_prepared
    (mul_nonneg (diskCost_pos Δ 1).le (pow_nonneg (zero_le_one.trans ht') _)) (hp T ht')
  have he := Strong.Hinge.reserve (δ := 1) q hc hr hν ht hV hh (zero_le_one.trans hB)
    le_rfl hd (v T).unit
  have step : Step (ξ T) 𝓜 (4*10^70*(C*(m*b)^36)) := by
    intro l s d hsize hpos hd'
    exact both q (v T) hr hg ha (Strong.Chord.cyclic q hc) hC'.le hT (hs T _ hC' hT hsize)
      hpos hd' hsize hl
  rw [mul_assoc 3,mul_assoc (4*10^70:ℝ)]
  exact step.priced (by positivity) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit
end
