module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Homogeneous

/-! Each successive registration of a single centered support
preserves its linear homogeneity. -/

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

variable {c} (b : c.Raw)
    (ha : ∀ i ∈ g.S, ∀ x (u : ℂ), b.atom (.inl i) (u • x) = u • b.atom (.inl i) x)
include b ha

theorem p_single {i : Finset g.X} {j : c.J} (hj : j ∈ c.r.domain)
    (he : c.r.label j = {.inl i}) (x : c.scalar.E) (u : ℂ) :
    c.p j (u • x) = u • c.p j x := by
  by_cases hs : admitted g.G g.S (c.r.label j)
  · obtain ⟨f,hf⟩ := b.register j hj hs
    have hm : (c.r.label j).card = 1 := by rw [he,card_singleton]
    have hi : i ∈ g.S := inl_mem_disjSum.mp
      (hs.subset (show Sum.inl i ∈ c.r.label j by rw [he]; exact mem_singleton_self _))
    rw [hf,hf,← lone (P := fun _ => b.E) f hm]
    apply congrArg f
    funext k
    obtain ⟨k,hk⟩ := k
    rw [he,mem_singleton] at hk
    change b.atom k (u • x) = u • b.atom k x
    rw [hk,ha i hi]
  rw [b.reject _ hj hs,b.reject _ hj hs,smul_zero]

theorem term_single {i : Finset g.X} {t : Finset c.J}
    (ht : t ∈ c.factors) (he : c.Single t i) (x : c.scalar.E) :
    fderiv ℂ (c.term t) 0 x = c.term t x := by
  refine homogeneous (c.term_analytic ht) x fun u => ?_
  obtain ⟨f,hf⟩ := c.linear t (mem_filter.mp ht).1 (mem_filter.mp ht).2
  have hv (y : c.scalar.E) : c.term t y = f (fun j => c.p j.val y) := hf (fun j => c.p j y)
  obtain ⟨j,hj,hi⟩ := he
  have hm : t.card = 1 := card_eq_one.mpr ⟨j,hj⟩
  rw [hv,hv,← lone f hm]
  apply congrArg f
  funext k
  have hm := (c.nonempty ht).1 k.property
  obtain ⟨k,hk⟩ := k
  rw [hj,mem_singleton] at hk
  exact p_single b ha hm ((congrArg c.r.label hk).trans hi) _ _

end Combine

end Layer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
