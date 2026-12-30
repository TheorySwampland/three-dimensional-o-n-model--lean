module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Signal.Simple
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Stable

/-! For a fixed shape only the finite incidence table of the
containment forest affects the signed program. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Signal

open MeasureTheory Finset
open scoped Classical
open Network Diagram Cut Filter
open scoped Topology

variable {α β κ : Type} [Fintype κ] {s : Shape} {A B : ℝ}

theorem Simple.lift {U V Y : Type*} [MeasurableSpace U] {f : U → V} {g : U → Y}
    (hf : Simple f) (h : ∀ x y, f x = f y → g x = g y) : Simple g := by
  obtain ⟨F,rfl⟩ := hf
  refine ⟨⟨g,fun y => ?_,?_⟩,rfl⟩
  · have he : g ⁻¹' {y} = F ⁻¹' (F '' (g ⁻¹' {y})) := by
      ext x
      exact ⟨fun hx => ⟨x,hx,rfl⟩,by
        rintro ⟨z,hz,hzx⟩
        exact (h x z hzx.symm).trans hz⟩
    rw [he]
    exact F.measurableSet_preimage _
  let p := fun z : F.range => g (SimpleFunc.mem_range.mp z.property).choose
  refine (Set.finite_range p).subset ?_
  rintro _ ⟨x,rfl⟩
  exact ⟨⟨F x,F.mem_range_self x⟩,h _ _ (SimpleFunc.mem_range.mp (F.mem_range_self x)).choose_spec⟩

omit [Fintype κ] in
theorem incidence (s : Shape) (hA : 2 ≤ A) (hB : A^2 < B) :
    Simple fun x : Drawing A B s => Forest.children A B x.val univ := by
  let f := fun x : Drawing A B s => Forest.children A B x.val univ
  refine ⟨⟨f,fun y => IsOpen.measurableSet ?_,Set.toFinite (Set.range f)⟩,rfl⟩
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have h := Mobius.Table.kids_stable hA hB
    (show x.val ∈ Weight.validClosure A B s from subset_closure x.property)
  filter_upwards [(continuous_subtypeVal.tendsto x).eventually h] with z hz
  have hh : 1 < A := one_lt_two.trans_le hA
  have he : f z = f x := by
    funext i
    rw [show f z i = _ from (Mobius.Table.kids_eq hh hB z.property i).symm,
      hz i,Mobius.Table.kids_eq hh hB x.property]
  exact he.trans hx

theorem program (S : Scheme s α β κ) (hA : 2 ≤ A) (hB : A^2 < B) :
    Simple fun x : Drawing A B s => S.program A B x.val := by
  refine (incidence s hA hB).lift fun x y h => ?_
  have he (m) : S.build A B x.val m = S.build A B y.val m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Scheme.build,Scheme.build,ih]
      funext i
      cases i with
      | inl => rfl
      | inr i => simp only [Scheme.step,h]
  rw [Scheme.program,Scheme.program,Scheme.branch,Scheme.branch,he,Forest.roots,Forest.roots,h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Signal
end
