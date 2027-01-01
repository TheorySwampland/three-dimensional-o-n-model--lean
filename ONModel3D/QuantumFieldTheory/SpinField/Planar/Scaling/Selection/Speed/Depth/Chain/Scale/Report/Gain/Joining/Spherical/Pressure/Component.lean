module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Equality

/-! Flatten the two registration sums into the admissible connected
products. This identifies which terms can survive at first order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure


open Reference Reference.Tuning Finset Translation.Vacuum
open Real (exp)
open scoped Classical Topology

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {R C L : ℝ}

namespace Layer

variable {g : Layer V}

open Fusion (Registration Exchange)
variable {h : Layer W}

namespace Combine

variable (c : Combine g h R C L)

open Fusion

def factors : Finset (Finset c.J) :=
  (sets h.H c.r.domain c.r.site).filter (lift (blocks c.proximity) c.r.label).Allowed

def product (t : Finset c.J) (x : V) :=
  c.π (c.Y (t.biUnion c.r.site) (∏ i ∈ t, c.label (c.scalar.ι x) i))

def term (t : Finset c.J) (z : c.scalar.E) :=
  c.Y (t.biUnion c.r.site) (∏ i ∈ t, c.label z i)

theorem terms (z : c.scalar.E) : c.packet z = ∑ t ∈ c.factors, c.term t z := by
  unfold packet Registration.decode factors
  let w := c.label z
  let Z := compatibleProduct (lift (blocks c.proximity) c.r.label) w
  let f := fun t : Finset c.J => c.Y (t.biUnion c.r.site) (Z t)
  have he (s : Finset h.X) :
      c.Y s (c.r.result w s) =
        ∑ t ∈ fiber (sets h.H c.r.domain c.r.site) (fun t => t.biUnion c.r.site) s, f t := by
    rw [Registration.result,merge,Translation.Vacuum.fold,map_sum]
    refine sum_congr rfl fun t ht => ?_
    obtain ⟨_,rfl⟩ := fiber_entry ht
    rfl
  change (∑ s ∈ h.S, c.Y s (c.r.result w s)) = _
  simp_rw [he]
  rw [show (∑ s ∈ h.S, ∑ t ∈ fiber (sets h.H c.r.domain c.r.site)
      (fun t => t.biUnion c.r.site) s, f t) = ∑ t ∈ sets h.H c.r.domain c.r.site, f t
    from by
      refine Eq.trans ?_ (sum_fiberwise_of_maps_to c.r.support f)
      refine sum_congr rfl fun s _ => sum_congr ?_ fun _ _ => rfl
      ext t
      simp only [fiber,mem_filter],sum_filter]
  refine sum_congr rfl fun t _ => ?_
  unfold f Z compatibleProduct
  split
  · rfl
  rw [map_zero]

theorem expand (x : V) : c.transfer x = ∑ t ∈ c.factors, c.product t x := by
  rw [transfer,c.terms,map_sum]
  rfl

end Combine

end Layer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
