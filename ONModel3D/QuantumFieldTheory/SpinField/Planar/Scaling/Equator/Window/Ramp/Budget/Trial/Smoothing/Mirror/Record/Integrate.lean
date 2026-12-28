module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Record.Apply
import Mathlib.Tactic.Ring

/-! Integrate the two ends successively. The function left by the
first integration is continuous and still reads only the opposite wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Record

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap.Arm
open NonGaussian (betaChi)
open WallGate

variable {Ω : Finset Site}
variable {o : ↥Ω} {s t : Side} {F G : Angles Ω → ℝ}

variable {K : Angles Ω → Angles Ω → ℝ} (ω : BondState s.area) (ξ : BondState t.area)

def integrateRight (o : ↥Ω) (t : Side) (G : Angles Ω → ℝ) (ξ : BondState t.area)
    (K : Angles Ω → Angles Ω → ℝ) (a : Angles Ω) :=
  ∫ b, Cluster.inner o ξ b * (G b * K a b) ∂XY.product ↥Ω

theorem continuous_integrateRight (o : ↥Ω) (hG : Continuous G) (hK : Continuous K.uncurry) :
    Continuous (integrateRight o t G ξ K) := by
  let H (a b : Angles Ω) := Cluster.inner o ξ b * (G b * K a b)
  have hc : Continuous H.uncurry := ((Cluster.continuous_inner o ξ).comp continuous_snd).mul
    ((hG.comp continuous_snd).mul hK)
  simpa only [Measure.restrict_univ] using!
    continuous_parametric_integral_of_continuous (μ := XY.product ↥Ω) hc isCompact_univ

theorem remove_right (ht : Ready o t) (hG : Continuous G) (hg : Reads t G)
    (hK : Continuous K.uncurry)
    (hr : ∀ z b c, (∀ i ∈ region Ω t.wall, b i = c i) → K z b = K z c)
    (F : Angles Ω → ℝ) (a : Angles Ω) :
    (∫ b, Cluster.inner o ω a * Cluster.inner o ξ b *
      applyTable o s F ω a (fun z => applyTable o t G ξ b (K z)) ∂XY.product ↥Ω) =
    copies Ω * (Cluster.inner o ω a * applyTable o s F ω a (integrateRight o t G ξ K)) := by
  have hH (z : Angles Ω) : Continuous fun b =>
      Cluster.inner o ξ b * applyTable o t G ξ b (K z) :=
    (Cluster.continuous_inner o ξ).mul (applyTable_continuous ξ o hG (continuous_curry z hK))
  simp_rw [mul_assoc (Cluster.inner o ω a)]
  rw [integral_const_mul, mul_left_comm (copies Ω), applyTable_mul ω o F a (copies Ω)]
  refine congrArg (Cluster.inner o ω a * ·) ?_
  simp_rw [applyTable_mul ω o F a]
  rw [applyTable_integral ω o F a hH]
  exact congrArg (applyTable o s F ω a) (funext fun z =>
    remove_table ξ ht hG hg (continuous_curry z hK) (hr z))

theorem remove_both (hs : Ready o s) (ht : Ready o t)
    (hF : Continuous F) (hf : Reads s F) (hG : Continuous G) (hg : Reads t G)
    (hK : Continuous K.uncurry)
    (hl : ∀ a c b, (∀ i ∈ region Ω s.wall, a i = c i) → K a b = K c b)
    (hr : ∀ z b c, (∀ i ∈ region Ω t.wall, b i = c i) → K z b = K z c) :
    (∫ a, ∫ b, Cluster.inner o ω a * Cluster.inner o ξ b *
      applyTable o s F ω a (fun z => applyTable o t G ξ b (K z))
        ∂XY.product ↥Ω ∂XY.product ↥Ω) =
    copies Ω ^ 2 * ∫ a, ∫ b, Cluster.inner o ω a * Cluster.inner o ξ b *
      (F a * G b) * K a b ∂XY.product ↥Ω ∂XY.product ↥Ω := by
  have hb (a c : Angles Ω) (ha : ∀ i ∈ region Ω s.wall, a i = c i) :
      integrateRight o t G ξ K a = integrateRight o t G ξ K c := by
    unfold integrateRight
    simp_rw [fun b => hl a c b ha]
  simp_rw [remove_right ω ξ ht hG hg hK hr F]
  rw [integral_const_mul, remove_table ω hs hF hf (continuous_integrateRight ξ o hG hK) hb,
    ← mul_assoc, ← sq]
  refine congrArg (copies Ω ^ 2 * ·) (integral_congr_ae (.of_forall fun a => ?_))
  dsimp only
  rw [integrateRight, ← integral_const_mul, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun b => by dsimp only; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Record
end
