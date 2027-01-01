module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Route.Retain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.History.Private

/-! Run a shorter sensing procedure on a deeper history, including the case of a channel with no input sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Route

open Critical Reference Finset
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Meet.Reading (project)
open Magnetic.Word.Cluster (Cell)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (add triple)
open Magnetic.Word.Trace (Post Near Path Support advance)
open Magnetic.Word.Track (report Sides)
open Magnetic.Word.Survey (Sensed privateLaw)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {m h B j n : ℕ}
    {K : Channel (width m) A} {S T U V : Finset Site} {a : Cell} {i : ℤ}

variable {b d : ℕ} {F : (↥S → A) → I → ℝ}

theorem pad (h : Sensed K b n F) (hd : n ≤ d) : Sensed K b d F := by
  induction n generalizing S I d with
  | zero =>
    rw [Sensed] at h
    obtain ⟨T,ht,hT,f,hf,rfl⟩ := h
    exact Sensed.lower ht hT hf
  | succ n ih =>
    obtain _|d := d
    · omega
    rw [Sensed] at h ⊢
    obtain ⟨T,ht,hT,R,hr,X,hX,G,hg,f,hf,he⟩ := h
    exact ⟨T,ht,hT,R,hr,X,hX,G,ih hg (Nat.le_of_succ_le_succ hd),f,hf,he⟩

theorem private_law (h : Sensed K b n F) : privateLaw F := by
  induction n generalizing S I with
  | zero =>
    rw [Sensed] at h
    obtain ⟨T,ht,_,f,hf,rfl⟩ := h
    exact ⟨fun _ _ => hf.1 ..,fun _ => hf.2 _⟩
  | succ n ih =>
    rw [Sensed] at h
    obtain ⟨T,ht,_,R,hr,X,hX,G,hg,f,hf,rfl⟩ := h
    have hp := ih hg
    refine ⟨fun x i => sum_nonneg fun z _ =>
      mul_nonneg ((K.block R (project hr x)).positive z).le
        (sum_nonneg fun y _ => mul_nonneg (hp.1 ..) ((hf y).1 ..)),fun x => ?_⟩
    rw [sum_comm]
    refine Eq.trans ?_ ((K.block R (project hr x)).total)
    refine sum_congr rfl fun z _ => ?_
    rw [← mul_sum,sum_comm]
    have hsum : ∀ j y, ∑ i, f j y i = 1 := fun j => (hf j).2
    simp only [← mul_sum,hsum,mul_one,hp.2]

def kernel (h : Sensed K b n F) : Kernel (↥S → A) I :=
  ⟨F,(private_law h).1,(private_law h).2⟩

theorem empty (h : Sensed K b n F) (hc : K.cell = ∅) : Sensed K b 0 F := by
  cases n with
  | zero => exact h
  | succ n =>
    rw [Sensed] at h
    rw [Sensed]
    obtain ⟨T,ht,hT,R,hr,X,hX,G,hg,f,hf,rfl⟩ := h
    have he : K.support R ⊆ T := by
      intro y hy
      simp [Channel.support,hc] at hy
    let H := fun x i => ∑ z, (K.block R (project he x)).mass z *
      ∑ j, G z j * f j x i
    have hh : Sensed K b (n+1) H := by
      rw [Sensed]
      exact ⟨T,Subset.refl _,hT,R,he,X,hX,G,hg,f,hf,rfl⟩
    exact ⟨T,ht,hT,H,private_law hh,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Route
end
