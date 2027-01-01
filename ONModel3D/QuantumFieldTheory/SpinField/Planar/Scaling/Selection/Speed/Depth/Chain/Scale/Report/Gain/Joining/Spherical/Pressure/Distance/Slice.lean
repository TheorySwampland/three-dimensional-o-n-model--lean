module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance.Assemble
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Component

/-! The derivative will be estimated after grouping the terms by
the total size of all the registrations in a component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance


open Reference Finset Translation.Vacuum Fusion
open Real (exp)
open scoped Classical

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {R C L : ℝ} {g : Layer V} {h : Layer W}

variable (c : Layer.Combine g h R C L)

def sizes := c.factors.image (volume c.sizing.l)

def group (k : ℕ) := c.factors.filter fun t => volume c.sizing.l t = k

def slice (k : ℕ) (x : c.scalar.E) := ∑ t ∈ group c k, c.term t x

theorem group_mem {k : ℕ} {t : Finset c.J} (ht : t ∈ group c k) :
    t ∈ sets h.H c.r.domain c.r.site ∧
      (lift (blocks c.proximity) c.r.label).Allowed t ∧ volume c.sizing.l t = k := by
  obtain ⟨ht,hk⟩ := mem_filter.mp ht
  exact ⟨(mem_filter.mp ht).1,(mem_filter.mp ht).2,hk⟩

theorem partition (x : c.scalar.E) : c.packet x = ∑ k ∈ sizes c, slice c k x := by
  rw [c.terms]
  exact (sum_fiberwise_of_maps_to
    (s := c.factors) (t := sizes c) (g := volume c.sizing.l)
    (fun _ ht => mem_image_of_mem _ ht) (fun t => c.term t x)).symm

theorem analytic (k : ℕ) (x : c.scalar.E) (hx : ‖x‖ ≤ 5*R) :
    AnalyticAt ℂ (slice c k) x := by
  unfold slice
  refine analyticAt_fun_sum _ fun t ht => ?_
  obtain ⟨hh,ha,_⟩ := group_mem c ht
  have he := c.r.part_analytic c.linear (c.analytic _ hx) hh
  simp only [compatibleProduct,ite_eq_left ha] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance
end
