module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Angular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Basis

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial.Mirror

/-! The quarter-turn condition identifies the sharp endpoint throughout
a finite energy band. Elimination acts on the whole orbit, so the
individual eigenvectors of an arbitrary basis need not have any parity. -/

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ s t p d : ℝ} {i j : Fin 3}
    {x y : Space G Δ}

open Real

def Quarter (x : Space G Δ) : Prop := turn G Δ 0 1 (-(π/2)) x = -x

theorem Quarter.energy (hq : Quarter x) (hc : G.IsConformal (fun _ => Δ))
    (hb : BoundedOrbit G Δ) (he : Eigen G Δ d x) (hl : Lowest x)
    (hd : d ≤ 3) (hx : x ≠ 0) : d = 3 := by
  let v : Primary G Δ d := ⟨x,he,hl⟩
  refine (turns hc hb d).energy (angular_positive hc hb d) hd (u := v) ?_ ?_
  · exact fun hv => hx (congrArg Subtype.val hv)
  · exact Subtype.ext hq

private theorem quarter_sub (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hq : Quarter x) (hl : Lowest x) (ht : UnitRadius t) (a : ℝ) :
    Quarter (flow G Δ t x - a • x) ∧ Lowest (flow G Δ t x - a • x) := by
  constructor
  · unfold Quarter at *
    rw [map_sub,map_smul,turn_flow hc hb ht (by decide : (0:Fin 3) ≠ 1),hq,map_neg,
      smul_neg,neg_sub_neg,neg_sub]
  intro i f
  rw [inner_sub_left,real_inner_smul_left,flow_symm hc hb ht,flow_P hc hb ht,
    real_inner_smul_right,hl i _,hl i _,mul_zero,mul_zero,sub_self]

section
variable {ι : Type} (b : ι → Space G Δ) (e : ι → ℝ)

private theorem sub_formula (hs : ∀ i, Eigen G Δ (e i) (b i)) (ht : UnitRadius t)
    (s : Finset ι) (c : ι → ℝ) (a : ℝ) :
    flow G Δ t (∑ i ∈ s, c i • b i) - a • (∑ i ∈ s, c i • b i) =
      ∑ i ∈ s, ((t^(e i) - a) * c i) • b i := by
  rw [map_sum,Finset.smul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_smul,hs i t ht,smul_smul,smul_smul,mul_comm (c i),← sub_smul,← sub_mul]

private theorem below (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hs : ∀ i, Eigen G Δ (e i) (b i)) (s : Finset ι)
    (hd : ∀ i ∈ s, e i < 3)
    (c : ι → ℝ) (hx : x = ∑ i ∈ s, c i • b i) (hq : Quarter x) (hl : Lowest x) :
    x = 0 := by
  classical
  induction s using Finset.induction_on generalizing x c with
  | empty => simpa using hx
  | @insert j s hj ih =>
    have he : Eigen G Δ (e j) x := by
      intro t ht
      apply sub_eq_zero.mp
      obtain ⟨hq',hl'⟩ := quarter_sub hc hb hq hl ht (t^(e j))
      refine ih (fun i hi => hd i (Finset.mem_insert_of_mem hi))
        (fun i => (t^(e i)-t^(e j))*c i) ?_ hq' hl'
      rw [hx,sub_formula b e hs ht,Finset.sum_insert hj,sub_self,zero_mul,zero_smul,zero_add]
    have hd' := hd j (Finset.mem_insert_self ..)
    by_contra hn
    exact hd'.ne (hq.energy hc hb he hl hd'.le hn)

end

theorem Quarter.endpoint (hq : Quarter x) (hc : G.IsConformal (fun _ => Δ))
    (hb : BoundedOrbit G Δ) (hl : Lowest x)
    (hf : FiniteDimensional ℝ (Band G Δ 3)) (hx : x ∈ Band G Δ 3) :
    Eigen G Δ 3 x := by
  classical
  let m := Multiple.Expansion.modes hc hb hf
  let b := fun i => (m.basis i).val
  let c := fun i => (m.basis.repr ⟨x,hx⟩) i
  have hsum : x = ∑ i, c i • b i := by
    have he := congrArg (fun v : Band G Δ 3 => v.val) (m.basis.sum_repr ⟨x,hx⟩)
    simpa only [Submodule.coe_sum,Submodule.coe_smul] using he.symm
  intro t ht
  apply sub_eq_zero.mp
  obtain ⟨hu,hv⟩ := quarter_sub hc hb hq hl ht (t^(3:ℝ))
  refine below b m.degree hc hb m.law
    (Finset.univ.filter fun i => m.degree i < 3)
    (fun _ hi => (Finset.mem_filter.mp hi).2)
    (fun i => (t^(m.degree i)-t^(3:ℝ))*c i) ?_ hu hv
  rw [hsum,sub_formula b m.degree m.law ht]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hi' => ?_
  have he : m.degree i = 3 := ((m.range i).2).eq_or_lt.resolve_right fun h =>
    hi' (Finset.mem_filter.mpr ⟨hi,h⟩)
  rw [he,sub_self,zero_mul,zero_smul]

end Insertion.Radial.Mirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
