module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost.Cast

/-! Use a real coordinate on an ordinary graph and a real multiple of the empty graph on every scalar correction. -/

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

namespace Axis

variable (q : Axis g m O)

def image (x : V) : g.Item → E
  | .inl i => scale b p k i.card (m.take i - (m.read i).smulRight m.empty) (q.pick i x)
  | .inr t => adjustment g.G
      (fun i => scale b p k i.card (m.read i) (q.pick i x)) t • m.empty

variable (t : Space.Vacuum.Parameters (g := g) O D R C L)

theorem ordinary {i : Finset g.X} (hi : i ∈ u.live) (x : V) :
    q.local_fee.atom t m.Y m.vacuum (.inl i) (q.ι x) =
      embed E (c⁻¹ • q.image x (.inl i)) := by
  change m.Y i (u.atSet ℂ (fun _ => Hull G) i (q.ι x)) -
    m.a i (u.atSet ℂ (fun _ => Hull G) i (q.ι x)) • m.vacuum = _
  rw [q.coordinate i hi x]
  exact m.center i _

theorem adjusted {s : Finset (Finset g.X)} (hs : s ⊆ g.S) (x : V) :
    adjustment g.G ((q.local_fee.field t).a x) s =
      adjustment g.G (fun i => scale b p k i.card (m.read i) (q.pick i x)) s := by
  unfold adjustment Gas.difference
  refine congrArg (fun z : ℝ => Real.exp (-z) - 1) ?_
  refine sum_congr rfl fun v hv => ?_
  refine congrArg (fun r : ℝ => (-1)^(s.card-v.card)*r)
    (congrArg Real.log ?_)
  unfold Gas.partition
  refine sum_congr rfl fun z hz => prod_congr rfl fun i hi => ?_
  have he := hs (mem_powerset.mp hv ((g.G.mem_families.mp hz).1 hi))
  change (Space.scalar u m.a (q.ι x) i).re = _
  rw [q.scalar (show i ∈ u.live by rw [q.live]; exact he),Complex.ofReal_re]

end Axis

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost
end
