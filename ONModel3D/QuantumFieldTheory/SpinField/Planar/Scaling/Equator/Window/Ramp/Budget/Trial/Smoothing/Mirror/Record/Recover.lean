module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Record.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Cube

/-! Sum over both bond states to recover the unmodified product
observable on the original lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Record

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap.Arm
open NonGaussian (betaChi)
open WallGate

variable {Ω : Finset Site}
variable {o : ↥Ω} {s t : Side} {F G : Angles Ω → ℝ}

theorem sum_both (hs : Ready o s) (ht : Ready o t) (hd : Remote o s t)
    (hF : Continuous F) (hf : Reads s F) (hG : Continuous G) (hg : Reads t G) :
    (∑ ω, ∑ ξ, ∫ a, ∫ b, both o s t F G ω ξ a b ∂XY.product ↥Ω ∂XY.product ↥Ω) =
      (∫ z, F z * G z * induced betaChi o Ω z ∂XY.product ↥Ω) / total o := by
  have hi (ω : BondState s.area) (ξ : BondState t.area) :
      Integrable (fun z => (sample Ω (kernel ω) z * F z * (sample Ω (kernel ξ) z * G z)) *
        induced betaChi o Ω z) (XY.product ↥Ω) :=
    ((((continuous_sample (continuous_kernel ω)).mul hF).mul
      ((continuous_sample (continuous_kernel ξ)).mul hG)).mul
        (continuous_graphWeight ..)).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp_rw [fun ω ξ => integrate_both ω ξ hs ht hd hF hf hG hg, ← Finset.sum_div]
  simp_rw [fun ω => (integral_finsetSum Finset.univ (fun ξ _ => hi ω ξ)).symm]
  rw [← integral_finsetSum _ (fun ω _ => integrable_finsetSum _ (fun ξ _ => hi ω ξ))]
  refine congrArg (· / total o) (integral_congr_ae (.of_forall fun z => ?_))
  have he (A : Finset Site) : (∑ ω : BondState A, sample Ω (kernel ω) z) = 1 :=
    sum_kernel A _
  dsimp only
  simp only [← Finset.sum_mul, ← Finset.mul_sum, he, one_mul]

theorem Ready.localize (hs : Ready o s) {X : Observable}
    (hx : DependsOn X (s.window : Set Site)) : DependsOn X (Ω : Set Site) :=
  fun _ _ h => hx (fun i hi => h i (hs.inside (hs.window hi)))

theorem Ready.reads (hs : Ready o s) {X : Observable}
    (hx : DependsOn X (s.window : Set Site)) : Reads s (sample Ω X) :=
  sample_depends (hs.window.trans hs.inside) hx

/-- Summing the two tables of bond states leaves exactly the original
expectation of the product of the two local observables. -/
theorem recover (hs : Ready o s) (ht : Ready o t) (hd : Remote o s t)
    {X Y : Observable} (hX : Continuous X) (hx : DependsOn X (s.window : Set Site))
    (hY : Continuous Y) (hy : DependsOn Y (t.window : Set Site)) :
    (∑ ω, ∑ ξ, ∫ a, ∫ b, both o s t (sample Ω X) (sample Ω Y) ω ξ a b
      ∂XY.product ↥Ω ∂XY.product ↥Ω) =
      ∫ σ, X σ * Y σ ∂(XY.freeLaw betaChi Ω).toMeasure :=
  (sum_both hs ht hd (continuous_sample hX) (hs.reads hx)
    (continuous_sample hY) (ht.reads hy)).trans
    (Cube.average o (hX.fun_mul hY) (fun _ _ h =>
      congrArg₂ (· * ·) (hs.localize hx h) (ht.localize hy h)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Record
end
