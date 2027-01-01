module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Linearization

/-! Each surviving first-order registration has a unique retained
child support. Group the derivative accordingly. -/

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

def Single (t : Finset c.J) (i : Finset g.X) :=
  ∃ j, t = {j} ∧ c.r.label j = {.inl i}

def single (i : Finset g.X) : V →L[ℝ] W :=
  ∑ t ∈ c.factors with c.Single t i,
    Cauchy.compress c.scalar.ι c.π (fderiv ℂ (c.term t) 0)

theorem Single.unique {c : Combine g h R C L} {t : Finset c.J} {i k : Finset g.X}
    (hi : c.Single t i) (hk : c.Single t k) : i = k := by
  obtain ⟨j,rfl,hj⟩ := hi
  obtain ⟨l,he,hl⟩ := hk
  obtain rfl := singleton_inj.mp he
  exact Sum.inl.inj (singleton_inj.mp (hj.symm.trans hl))

theorem Single.mem {c : Combine g h R C L} {t : Finset c.J} {i : Finset g.X}
    (hi : c.Single t i) (ht : t ∈ c.factors) : i ∈ g.S := by
  obtain ⟨j,rfl,hj⟩ := hi
  have hv := c.r.inside j ((c.nonempty ht).1 (mem_singleton_self _))
  have hs := mem_powerset.mp (mem_filter.mp hv).1
  rw [hj] at hs
  exact inl_mem_disjSum.mp (hs (mem_singleton_self _))

theorem first_sum : c.first = ∑ i ∈ g.S, c.single i := by
  unfold first single
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  by_cases hd : c.DirectTerm t
  · rw [ite_eq_left hd]
    obtain ⟨j,hj,i,hi⟩ := hd
    have hs : c.Single t i := ⟨j,hj,hi⟩
    rw [sum_eq_single_of_mem i (hs.mem ht),ite_eq_left hs]
    exact fun k _ hk => ite_eq_right (fun he => hk (Single.unique he hs))
  rw [ite_eq_right hd]
  symm
  refine sum_eq_zero fun i _ => ite_eq_right ?_
  rintro ⟨j,he,hi⟩
  exact hd ⟨j,he,i,hi⟩

end Combine

end Layer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
