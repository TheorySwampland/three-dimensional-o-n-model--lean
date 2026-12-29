module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Scale.Radius
public import UniqueCFT.Conformal.Pressure.Budget.Cap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose the numerical ceiling before taking any subsequence or selecting a net. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

open Set Real Filter MeasureTheory StatisticalMechanics
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Modular.Inclusion
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Pulse
open NonGaussian (betaChi)
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {t : ℕ → ℝ} {V : Filter Light.Index} {U : Ultrafilter ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}

open UniqueCFT.Geometry.Pulse (above)
open PulseWord.Algebra Pressure.Budget

def ProbePrice (G : Ground H) (Z : ℝ) : Prop :=
  ∀ w : ℝ, 0 < w → chargeAt G.vacuum (planeNet G.net (above 0)).commutant
    (planeNet G.net (opening (w/2))).commutant (planeNet G.net (probe w)) ≤ ENNReal.ofReal Z

universe u

theorem common_price (hν : IsFreeBoundaryState betaChi ν) :
    ∃ Z : ℝ, 0 ≤ Z ∧ ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
      {G : Ground H} {t : ℕ → ℝ} {V : Filter Light.Index} [V.NeBot] {U : Ultrafilter ℕ},
      Source G t V → Tendsto t U atTop → V ≤ Light.mesh U → ∀ s, ProbePrice (Scale.ground G s) Z := by
  obtain ⟨K,hK,hk⟩ := Light.one_large hν (show (0:ℝ) < 1/16 by norm_num)
    (show (0:ℝ) < 1/256 by norm_num) (show (1:ℝ)/16 < 1/4 by norm_num)
    (show (1:ℝ)/256 < 1/4 by norm_num)
  refine ⟨K,hK,?_⟩
  intro H _ _ _ _ G t V _ U q ht hV s w hw
  have ht' : Tendsto (fun i => t i + s) U atTop :=
    tendsto_atTop_add_const_right (U : Filter ℕ) s ht
  have h₀ : 0 < w/4 := by positivity
  have h₁ : w/4 < w/2 := by linarith only [hw]
  apply Room.charge (w := w/16) (h := w/256) hν ht' hV q.unit (Scale.planar q.planar s)
    (Scale.rigid q.rigid s) (Scale.circle (q.circles _ (exp_pos s))) (Scale.outer q.outer s)
    (q.pairs.shift s) (q.enlarged.shift s) (by linarith only [hw])
    (by linarith only [hw]) h₀ h₀ h₁ h₁
  have hw' : Tendsto (fun r : ℝ => r*w) atTop atTop := tendsto_id.atTop_mul_const hw
  filter_upwards [hw'.eventually hk] with r hr'
  simpa only [mul_assoc,div_eq_mul_inv,one_mul] using hr'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
