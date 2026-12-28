module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Exponential
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Moment

/-! The true magnetic prior supplies uniform controls for report
coordinates from the variances of two positive windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open Fixed.Construction

variable {μ : FieldLaw 2} {B : ℝ} {p q : RealTest}

theorem controlled_window (hm : RegularLaw μ) (hq : Window q)
    (hB : 0 ≤ B) (hu : (moment μ [q] [q]).re ≤ B) (i : Fin 2) :
    Posterior.Controlled μ (Signal.rate B) (max 2 B) (fun ω => ω (componentTest i q)) :=
  controlled_of_even hB (continuous_eval_const _).measurable
    (fun _ => integrable_power hm.products _ _) (component_even hm hq hB hu i)

theorem controlled_component (hm : RegularLaw μ) (hq : Window q) (hp : Window p)
    (hB : 0 ≤ B) (hu : (moment μ [q] [q]).re ≤ B) (hv : (moment μ [p] [p]).re ≤ B) (i : Fin 2) :
    Posterior.Controlled μ (Signal.rate (4*B)) (max 2 (4*B))
      (fun ω => ω (componentTest i (q-p))) :=
  controlled_of_even (by positivity) (continuous_eval_const _).measurable
    (fun _ => integrable_power hm.products _ _) (component_sub_even hm hq hp hB hu hv i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
