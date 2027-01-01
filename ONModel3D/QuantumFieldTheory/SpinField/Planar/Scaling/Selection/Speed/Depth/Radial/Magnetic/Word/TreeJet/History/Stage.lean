module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.History.Block

/-! Expose one sensing layer with the continuation and its finite output type. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Critical Reference Finset
open Meet.Erase (inputs rows)
open Meet.Reading (project)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {m b c n : ℕ} {K : Channel (width m) A} {S T : Finset Site}

namespace History

structure Stage (K : Channel (width m) A) (b n : ℕ) {S : Finset Site}
    (F : (↥S → A) → I → ℝ) where
  retained : Finset Site
  inside : retained ⊆ S
  size : retained.card ≤ b
  hidden : Finset Site
  covers : K.support hidden ⊆ S
  out : Type
  [finite : Fintype out]
  continuation : (↥hidden → A) → out → ℝ
  sensed : Sensed K b n continuation
  read : out → (↥retained → A) → I → ℝ
  law : ∀ a, privateLaw (read a)
  value : ∀ y i, F y i = (K.block hidden (project covers y)).mean
    (fun z => ∑ j, continuation z j * read j (project inside y) i)

def stage {F : (↥S → A) → I → ℝ} (h : Sensed K b (n+1) F) : Stage K b n F :=
  Classical.choice <| by
    rw [Sensed] at h
    obtain ⟨U,u,hb,R,r,X,hX,P,hP,f,hf,rfl⟩ := h
    exact ⟨⟨U,u,hb,R,r,X,P,hP,f,hf,fun _ _ => rfl⟩⟩

theorem incl (T : I → Finset Site) (i : I) : T i ⊆ univ.biUnion T :=
  fun _ h => mem_biUnion.mpr ⟨i,mem_univ i,h⟩

theorem size (T : I → Finset Site) (a : I → ℕ)
    (h : ∀ i, (T i).card ≤ a i) (hb : ∑ i, a i ≤ b) :
    (univ.biUnion T).card ≤ b :=
  card_biUnion_le.trans ((sum_le_sum fun i _ => h i).trans hb)

variable {O : I → Type} [∀ i, Fintype (O i)]

omit [Fintype A] in
theorem joint (T : I → Finset Site) (f : ∀ i, (↥(T i) → A) → O i → ℝ)
    (h : ∀ i, privateLaw (f i)) :
    privateLaw (S := univ.biUnion T) (I := ∀ i, O i)
      (fun y u => ∏ i, f i (project (incl T i) y) (u i)) := by
  refine ⟨fun _ _ => prod_nonneg fun i _ => (h i).1 ..,fun y => ?_⟩
  rw [← Fintype.prod_sum]
  exact prod_eq_one fun i _ => (h i).2 _

end History

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
