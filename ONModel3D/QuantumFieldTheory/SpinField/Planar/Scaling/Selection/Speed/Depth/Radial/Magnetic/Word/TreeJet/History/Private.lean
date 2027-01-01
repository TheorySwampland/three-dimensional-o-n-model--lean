module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Sensed

/-! A local randomized observation can be retained at the bottom of an arbitrarily deep history. -/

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

omit [Fintype A] in
theorem privateLaw.pair {U : Finset Site} (h : S ⊆ U) (k : T ⊆ U)
    {f : (↥S → A) → I → ℝ} {g : (↥T → A) → J → ℝ}
    (hf : privateLaw f) (hg : privateLaw g) :
    privateLaw (S := U) (I := I × J) (fun x i => f (project h x) i.1 * g (project k x) i.2) := by
  refine ⟨fun _ _ => mul_nonneg (hf.1 ..) (hg.1 ..),fun x => ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum,hg.2,mul_one,hf.2]

namespace Sensed

theorem widen {F : (↥S → A) → I → ℝ}
    (hf : Sensed K b n F) (h : b ≤ c) : Sensed K c n F := by
  induction n generalizing S I with
  | zero =>
    rw [Sensed] at hf ⊢
    obtain ⟨U,hu,hc,f,hf,he⟩ := hf
    exact ⟨U,hu,hc.trans h,f,hf,he⟩
  | succ n ih =>
    rw [Sensed] at hf ⊢
    obtain ⟨U,hu,hc,R,hr,X,hX,G,hg,f,hf,he⟩ := hf
    exact ⟨U,hu,hc.trans h,R,hr,X,hX,G,ih hg,f,hf,he⟩

theorem lower (ht : T ⊆ S) (hc : T.card ≤ b) {f : (↥T → A) → I → ℝ}
    (hf : privateLaw f) :
    Sensed K b n (S := S) (fun x => f (project ht x)) := by
  induction n generalizing S T I with
  | zero => rw [Sensed]; exact ⟨T,ht,hc,f,hf,rfl⟩
  | succ n ih =>
    have he : K.support ∅ ⊆ S := by simp [Channel.support]
    have hg : privateLaw (S := ∅) (A := A) (I := Unit) (fun _ _ => 1) := by
      constructor <;> simp
    rw [Sensed]
    refine ⟨T,ht,hc,∅,he,Unit,inferInstance,(fun _ _ => 1),
      ih (S := ∅) (Subset.refl _) (by simp) hg,fun _ => f,fun _ => hf,?_⟩
    funext y i
    have hz := (K.block ∅ (project he y)).total
    rw [Fintype.sum_unique] at hz
    simp only [Fintype.sum_unique,one_mul,hz]

theorem copy (ht : T ⊆ S) (hc : T.card ≤ b) :
    Sensed K b n (S := S) (I := ↥T → A) (fun x i => if project ht x = i then 1 else 0) := by
  refine lower ht hc (f := fun x i => if x = i then 1 else 0) ?_
  exact ⟨fun x i => by dsimp only; split <;> simp,fun x => by simp⟩

end Sensed

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
