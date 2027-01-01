module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Retained

/-! Linear terms are indexed by singleton components carrying a
single retained object of the child layer. -/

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

open Fusion (Direct component)

variable {t : Finset c.J}

def DirectTerm (t : Finset c.J) := ∃ j, t = {j} ∧ Direct (c.r.label j)

theorem nonempty (ht : t ∈ c.factors) :
    t ⊆ c.r.domain ∧ t.Nonempty := by
  have hh := mem_filter.mp (mem_filter.mp ht).1
  exact ⟨mem_powerset.mp hh.1,hh.2.1⟩

theorem term_analytic (ht : t ∈ c.factors) :
    AnalyticAt ℂ (c.term t) 0 := by
  have h₀ : ‖(0 : c.scalar.E)‖ ≤ 5*R := by
    rw [norm_zero]
    exact mul_nonneg (by norm_num) c.scalar.radius.le
  have he := c.r.part_analytic c.linear (c.analytic _ h₀) (mem_filter.mp ht).1
  simp only [Fusion.compatibleProduct,ite_eq_left (mem_filter.mp ht).2] at he
  exact he

theorem first_zero (b : c.Raw) (ht : t ∈ c.factors) (hd : ¬ c.DirectTerm t) :
    fderiv ℂ (c.term t) 0 = 0 := by
  obtain ⟨f,hf⟩ := c.linear t (mem_filter.mp ht).1 (mem_filter.mp ht).2
  have he : c.term t = fun x => f (fun j => c.p j.val x) :=
    funext fun x => hf (fun j => c.p j x)
  have hi := (c.nonempty ht).1
  have h₀ : ‖(0 : c.scalar.E)‖ ≤ 5*R := by
    rw [norm_zero]
    exact mul_nonneg (by norm_num) c.scalar.radius.le
  rw [he]
  exact (Fusion.nonsingle f (p := c.p) (fun j hj => c.analytic _ h₀ _ (hi hj))
    (fun j hj => b.origin _ (hi hj))
    (hit := fun j => Direct (c.r.label j)) (fun j hj => b.derivative_zero j (hi hj)) hd).fderiv

end Combine

end Layer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
