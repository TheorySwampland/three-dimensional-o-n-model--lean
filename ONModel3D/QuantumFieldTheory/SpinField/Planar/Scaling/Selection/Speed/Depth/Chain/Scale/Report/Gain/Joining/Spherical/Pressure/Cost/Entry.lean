module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost.Label

/-! The analytic label on a real input is precisely the encoded, priced real packet, including forbidden clusters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost


open Finset Real
open Acceleration.Scalar
open Spherical.Projection (Canvas)
open Spherical.Projection.Carrier
open scoped Classical

variable {X G E : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {b p c D H : ℝ}

open Reference Translation.Vacuum
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Layer V}
    [Fintype g.X] {u : Canvas g.X} {m : Gauge u G E k b p c D H}
    {O : g.X → Finset g.X} {R C L : ℝ}

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {h : Layer W}
    {J : Type} {F₀ : Gas g.Item}
    {r : Fusion.Registration (blocks F₀) (Translation.Vacuum.next F₀ g.G g.S) h.H h.S J}
    {B e : ℝ} {s : r.Sizing id (Geometry.rate k) (D*(5*R)) B}

namespace Axis
variable (q : Axis g m O) (t : Space.Vacuum.Parameters (g := g) O D R C L)
    (f : Process s E c e) (hc : (H + D) * (5*R) ≤ s.C)

theorem entry {x : V} (hx : ‖x‖ ≤ R+R) {j : J} (hj : j ∈ r.domain) :
    (q.label t f hc).run j (q.ι x) = embed E (e • q.value f x j) := by
  by_cases ha : admitted g.G g.S (r.label j)
  · rw [Space.Label.run,ite_eq_left ha,value,ite_eq_left ha]
    refine Eq.trans ?_ (f.real j hj (fun i => q.image x i.val))
    exact congrArg (f.op j) (funext fun i => q.real t hx (ha.subset i.property))
  rw [Space.Label.run,ite_eq_right ha,value,ite_eq_right ha,smul_zero,map_zero]

end Axis

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost
end
