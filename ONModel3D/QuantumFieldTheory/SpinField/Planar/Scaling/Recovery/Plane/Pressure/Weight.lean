module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Chart

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure

open StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open LayerBridge.Twist (graphWeight)
open Stress.Fixed.Construction.WallGate
open XY.Current (internalBonds mem_internal internal_subset)

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]

/-- The periodic weight of the bonds retained by an injective chart is the
finite lattice weight evaluated on the same site values. -/
theorem inner_weight {p : Site →+ T} {Ω : Finset Site} (c : T) (o : ↥Ω)
    (hp : Set.InjOn p (Ω : Set Site)) (A : Finset T) (z : T → Circle) :
    graphWeight Prod.fst (tip p) (innerBond p c Ω A) z =
      Tube.weight betaChi o (retained p c Ω A) (z ∘ chart p c Ω) := by
  let E := retained p c Ω A
  let F (e : LatticeBond) := betaChi * XY.re (z (place p c e.1) / z (place p c (target e)))
  let G (e : T × Fin 3) := innerBond p c Ω A e * XY.re (z e.1 / z (tip p e))
  have hE (e : LatticeBond) (he : e ∈ E) :
      e ∈ internalBonds Ω ∧ place p c e.1 ∈ A := Finset.mem_filter.mp he
  have hinj : Set.InjOn (slot p c) (E : Set LatticeBond) := by
    intro e he f hf h
    have hx : p e.1 = p f.1 := add_left_cancel (congrArg Prod.fst h)
    exact Prod.ext (hp (mem_internal.mp (hE e he).1).1 (mem_internal.mp (hE f hf).1).1 hx)
      (congrArg (fun e : T × Fin 3 => e.2) h)
  have hzero (e : T × Fin 3) (he : e ∉ E.image (slot p c)) : G e = 0 := by
    by_cases hs : e ∈ support p c Ω
    · obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hs
      have hn : place p c f.1 ∉ A := fun ha =>
        he (Finset.mem_image.mpr ⟨f,Finset.mem_filter.mpr ⟨hf,ha⟩,rfl⟩)
      have hb : bond A (slot p c f) = 0 := ite_eq_right hn
      dsimp only [G]
      rw [innerBond,ite_eq_left hs,hb,zero_mul]
    · simp only [G,innerBond,ite_eq_right hs,zero_mul]
  have hleft : (∑ e, G e) = ∑ e ∈ E, F e := by
    rw [← Finset.sum_subset (Finset.subset_univ (E.image (slot p c)))
      (fun e _ he => hzero e he),Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun e he => ?_
    have hs : slot p c e ∈ support p c Ω := Finset.mem_image.mpr ⟨e,(hE e he).1,rfl⟩
    have hb : bond A (slot p c e) = betaChi := ite_eq_left (hE e he).2
    dsimp only [G]
    rw [innerBond,ite_eq_left hs,hb,tip_slot]; rfl
  have hsub : E ⊆ incidentBonds Ω := fun e he => internal_subset (hE e he).1
  have hright : (∑ e : ↥(incidentBonds Ω), Tube.coupling betaChi Ω E e *
      XY.re ((z ∘ chart p c Ω) (first o e) / (z ∘ chart p c Ω) (last o e))) =
      ∑ e ∈ E, F e := by
    calc
      _ = ∑ e : ↥(incidentBonds Ω), if e.val ∈ E then F e.val else 0 := by
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases he : e.val ∈ E
        · obtain ⟨ha,hb⟩ := mem_internal.mp (hE e.val he).1
          simp only [Tube.coupling,ite_eq_left he,first,last,index,dite_eq_left ha,
            dite_eq_left hb,Function.comp_apply,chart,F]
        · simp only [Tube.coupling,ite_eq_right he,zero_mul]
      _ = ∑ e ∈ (incidentBonds Ω).filter (fun e => e ∈ E), F e := by
        rw [Finset.sum_coe_sort (incidentBonds Ω)
          (fun e : LatticeBond => if e ∈ E then F e else 0),Finset.sum_filter]
      _ = _ := by
        congr 1
        ext e
        rw [Finset.mem_filter]
        exact ⟨And.right,fun he => ⟨hsub he,he⟩⟩
  exact congrArg Real.exp (hleft.trans hright.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure
end
