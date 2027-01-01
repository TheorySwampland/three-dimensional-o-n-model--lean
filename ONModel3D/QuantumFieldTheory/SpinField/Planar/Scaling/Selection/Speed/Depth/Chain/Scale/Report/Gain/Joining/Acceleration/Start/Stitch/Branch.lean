module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Independent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Base

/-! Separate ordinary and density components of a branch. Each differentiated contribution carries exactly one Jacobian, even inside a product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch

open Finset Network Network.Flow Network.Flow.Mark
open Letter.Period.Magnetic.Insertion.Tree (Branch Wall Template)
open Spherical Spherical.Mixed
open Spherical.Mixed.Magnetic (Carries Compatible allowed)
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

variable {κ J ι : Type} [CommRing J] {z w u : Atlas.Space}
    {x y : Branch (Space J) ι} {a : J} {h t : Space J}
    {L H P : Space J →ₗ[J] J}

theorem carry_zero : Carries z w (0 : Space J) 0 :=
  ⟨Submodule.zero_mem _,map_zero _⟩

theorem carry_add {s r : Space J} (h₁ : Carries z w h t) (h₂ : Carries z w s r) :
    Carries z w (h+s) (t+r) :=
  ⟨Submodule.add_mem _ h₁.1 h₂.1,by rw [map_add,h₁.2,h₂.2]⟩

theorem carry_neg (h₁ : Carries z w h t) : Carries z w (-h) (-t) :=
  ⟨Submodule.neg_mem _ h₁.1,by rw [map_neg,h₁.2]⟩

structure Matched (z w : Atlas.Space) (a : J) (x y : Branch (Space J) ι) : Prop where
  base : Carries z w x.base y.base
  missing : Carries z w x.missing y.missing
  closed : Carries z w x.closed (a • y.closed)
  total : Carries z w x.total (a • y.total)
  first : ∀ i, Carries z w (x.first i) (y.first i)
  second : ∀ i, Carries z w (x.second i) (a • y.second i)

namespace Matched

theorem leaf (h₀ : Carries z w h t) :
    Matched z w a (Branch.leaf (ι := ι) h) (Branch.leaf t) := by
  have hh : Carries z w (0 : Space J) (a • (0 : Space J)) := by
    rw [smul_zero]
    exact carry_zero
  exact ⟨h₀,carry_zero,hh,hh,fun _ => carry_zero,fun _ => hh⟩

theorem one : Matched z w a (1 : Branch (Space J) ι) 1 := leaf Carries.one

theorem openPart (h : Matched z w a x y) :
    Carries z w x.openPart y.openPart := h.base.sub h.missing

theorem mul {v r : Branch (Space J) ι} (hx : Matched z w a x y) (hv : Matched z w a v r) :
    Matched z w a (x*v) (y*r) := by
  have pair {m n p q : Space J} (hm : Carries z w m (a • n)) (hp : Carries z w p (a • q)) :
      Carries z w (m*v.base+x.base*p) (a • (n*r.base+y.base*q)) := by
    rw [smul_add,← smul_mul_assoc,← mul_smul_comm]
    exact carry_add (hm.mul hv.base) (hx.base.mul hp)
  exact ⟨hx.base.mul hv.base,carry_add (hx.missing.mul hv.base) (hx.base.mul hv.missing),
    pair hx.closed hv.closed,pair hx.total hv.total,
    fun i => carry_add ((hx.first i).mul hv.base) (hx.base.mul (hv.first i)),
    fun i => pair (hx.second i) (hv.second i)⟩

theorem prod {β : Type} {s : Finset β} {v r : β → Branch (Space J) ι}
    (h : ∀ i ∈ s, Matched z w a (v i) (r i)) :
    Matched z w a (∏ i ∈ s, v i) (∏ i ∈ s, r i) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,prod_empty]; exact one
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact (h _ (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

end Matched

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch
end
