module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Representative

/-! External support is stable under finite sums and products. A separate exterior letter needs only a gap from the domain and from each original protected disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture

open Network Network.Flow
open Network.Flow.Mark (Book Space word Leg)
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Insertion
open Letter.Period.Magnetic.Insertion.Tree.Route (hit)
open Letter.Period.Magnetic.Insertion.Chain (up down any_cut)
open Letter.Period.Magnetic.Insertion.Tree.Route.Remote (count_left count_right count_drop)
open Network.Flow.Room (Cut Proper)
open Finset Filter
open scoped Classical


open Network.Flow.Mark (token word_join)
open Spherical Spherical.Mixed
open Speed.Depth.Radial.Magnetic.Word
open Letter.Period.Magnetic.Insertion.Tree (Branch Template)
open Critical (Spacing)
variable {κ J : Type} [CommRing J] {F : Network.Flow.Frame κ}
    {Ω : Set (Point 2)} {O v w : Family}
local notation "ρ" => QFTInfra.Foundation.radius
local notation "R" => remoteSpace J F Ω O

def Far (F : Frame κ) (Ω : Set (Point 2)) (O : Family) (x : Point 2) : Prop :=
  (∃ ε > 0, ∀ y ∈ Ω, ε ≤ ρ (y-x)) ∧
    ∀ i, F.protect * (O.2 i).last F.ratio.val < ρ ((O.2 i).center - x)

theorem far_iff : Remote F Ω O w ↔ ∀ i, Far F Ω O (w.2 i).center := by
  have he (t : Item) : t.pin.1 = t.center := by cases t <;> rfl
  constructor
  · intro h i
    refine ⟨?_,fun j => h.2 j i⟩
    rw [← he]
    exact h.1 i
  intro h
  refine ⟨fun i => ?_,fun i j => (h j).2 i⟩
  rw [he]
  exact (h i).1

theorem Remote.join (hv : Remote F Ω O v) (hw : Remote F Ω O w) :
    Remote F Ω O (Flow.join v w) := by
  apply far_iff.mpr
  intro i
  cases i using Fin.addCases with
  | left j => simpa only [Flow.join,Fin.append_left] using far_iff.mp hv j
  | right j => simpa only [Flow.join,Fin.append_right] using far_iff.mp hw j

theorem remote_word (h : Remote F Ω O w) (hw : Plain w) : word J w ∈ R :=
  Submodule.subset_span ⟨w,hw,h,rfl⟩

theorem remote_token {x : Leg} (h : Far F Ω O x.1) : token J x ∈ R := by
  let v := Flow.leaf ((x.1,x.2.1),x.2.2)
  have hp : Remote F Ω O v := far_iff.mpr fun _ => h
  have hm := remote_word (J := J) hp (fun _ => rfl)
  change (∏ _ : Fin 1, token J x) ∈ _ at hm
  rwa [Fin.prod_univ_one] at hm

theorem remote_one : (1 : Space J) ∈ R := by
  let v : Family := ⟨0,Fin.elim0⟩
  have hp : Remote F Ω O v := far_iff.mpr (fun i => Fin.elim0 i)
  have hm := remote_word (J := J) hp (fun i => Fin.elim0 i)
  simpa only [word,v,Fintype.prod_empty] using hm

theorem remote_mul {x y : Space J} (hx : x ∈ R) (hy : y ∈ R) : x*y ∈ R := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v,hv,h,rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w,hw,hh,rfl⟩ := hy
      rw [← word_join]
      exact remote_word (h.join hh) (hv.join hw)
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
    | smul r y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hy
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x z _ _ hx hz => rw [add_mul]; exact Submodule.add_mem _ hx hz
  | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx

theorem remote_product {ι : Type} {s : Finset ι} {x : ι → Space J}
    (hx : ∀ i ∈ s, x i ∈ R) : ∏ i ∈ s, x i ∈ R := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact remote_one
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact remote_mul (hx _ (mem_insert_self ..)) (ih fun j hj => hx j (mem_insert_of_mem hj))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
