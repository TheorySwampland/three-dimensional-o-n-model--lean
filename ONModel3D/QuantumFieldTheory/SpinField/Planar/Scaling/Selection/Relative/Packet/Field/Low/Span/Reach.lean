module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Span.Range

/-! The exterior readings form a submodule even when each reading
uses its own table. Taking unions of distant supports realizes sums
at the same radial cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Span

open Critical MeasureTheory Reference Meet.Reading
open Stress
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} (v : Model Q Δ m A) (N : ℕ)

def inner : Submodule ℝ (band Q Δ) := LinearMap.range (inside v N)

def outer : Submodule ℝ (band Q Δ) where
  carrier := {w | ∃ (T : Finset Site) (ht : distant (Model.ball N) T) (g : (↥T → A) → ℝ),
    outside v N ht g = w}
  zero_mem' := ⟨∅,⟨Finset.notMem_empty _,fun i h => (Finset.notMem_empty i h).elim⟩,
    0,map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨T,ht,f,rfl⟩ ⟨S,hs,g,rfl⟩
    have hu : distant (Model.ball N) (T ∪ S) := by
      refine ⟨fun h => (Finset.mem_union.mp h).elim ht.1 hs.1,fun i h => ?_⟩
      exact (Finset.mem_union.mp h).elim (ht.2 i) (hs.2 i)
    obtain ⟨a,ha⟩ := enlarge v N (ht := ht) hu Finset.subset_union_left f
    obtain ⟨b,hb⟩ := enlarge v N (ht := hs) hu Finset.subset_union_right g
    refine ⟨_,hu,a+b,?_⟩
    rw [map_add,ha,hb]
  smul_mem' := by
    rintro c _ ⟨T,ht,f,rfl⟩
    exact ⟨_,ht,c • f,map_smul _ _ _⟩

theorem inner_mem (f : (↥(box N) → A) → ℝ) :
    let := v.system.finite 3
    (band Q Δ).orthogonalProjectionOnto ((v.cylinder f).read v.system) ∈ inner v N :=
  ⟨f,rfl⟩

theorem outer_mem {T : Finset Site} (ht : distant (Model.ball N) T) (g : (↥T → A) → ℝ) :
    let := v.system.finite 3
    (band Q Δ).orthogonalProjectionOnto
      (Radial.outward v.system 0 (Model.ball N) ⟨_,(support v ht g).choose_spec⟩) ∈ outer v N :=
  ⟨T,ht,g,rfl⟩

theorem inner_top (h : inner v N = ⊤) : Inner v := by
  let := v.system.finite 3
  intro w hw
  have hm : (⟨w,hw⟩ : band Q Δ) ∈ inner v N := h.symm ▸ Submodule.mem_top
  obtain ⟨f,hf⟩ := hm
  refine ⟨N,f,?_⟩
  change (band Q Δ).orthogonalProjectionOnto ((v.cylinder f).read v.system) = ⟨w,hw⟩ at hf
  have hr := (band Q Δ).sub_starProjection_mem_orthogonal ((v.cylinder f).read v.system)
  rw [Submodule.starProjection_apply,hf] at hr
  exact hr

theorem outer_top (h : outer v N = ⊤) : Outer v := by
  let := v.system.finite 3
  intro w hw
  have hm : (⟨w,hw⟩ : band Q Δ) ∈ outer v N := h.symm ▸ Submodule.mem_top
  obtain ⟨T,ht,f,hf⟩ := hm
  let x : Radial.exterior v.system 0 (Model.ball N) := ⟨_,(support v ht f).choose_spec⟩
  let y := Radial.outward v.system 0 (Model.ball N) x
  change (band Q Δ).orthogonalProjectionOnto y = ⟨w,hw⟩ at hf
  refine ⟨⟨Model.ball N,?_,T,ht.1,f,(support v ht f).choose,(support v ht f).choose_spec,?_⟩⟩
  · unfold Model.ball
    dsimp
    linarith [Nat.cast_nonneg (α := ℝ) N]
  have hr := (band Q Δ).sub_starProjection_mem_orthogonal y
  rw [Submodule.starProjection_apply,hf] at hr
  exact hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Span
end
