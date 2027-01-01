module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Route.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Route.Capacity

/-! Construct the actual sparse path recursively. Each level spends its new letters once and carries the remaining complete rims upward. -/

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

open Magnetic.Word.Cluster (rings thick)
variable {s : Finset Cell} {d L k b : ℕ} {F : (↥S → A) → I → ℝ}
    [Nonempty A] (c : Capacity m B j d L)

include c in
omit [Nonempty A] in
theorem start (hs : S ⊆ box (radius L 0)) (hi : i.natAbs ≤ B*j)
    (P : Kernel (↥S → A) I) :
    Path K B j 0 i P := by
  refine Path.start ⟨hi,c.fits (Nat.zero_le _) hs⟩
    ⟨0,by rw [norm_zero]; exact (Real.exp_pos _).le,_,c.near,S,?_,Subset.refl _,P,rfl⟩
  intro v hv
  rw [Block.mem_move_box,sub_zero]
  exact mem_box_norm.mp (hs hv)

include c in
set_option maxHeartbeats 2400000 in
theorem build (hm : 1 ≤ m) (hc : Meet.Mixing.Interior K) (hk : k ≤ d)
    (hi : i.natAbs + k ≤ B*j)
    (hF : Sensed K b k F) (ht : thick (j^3) s)
    (hS : S ∪ rings (j^3) s ⊆ box (radius L k))
    (hL : Cluster.cost (j^3) s + k*(b*(j^3+j^3)) ≤ L) :
    ∃ r ≤ k*(3 + 3*L), Path K B j r i (packed (kernel hF) (rings (j^3) s)) := by
  induction k generalizing i S I s with
  | zero =>
    exact ⟨0,Nat.zero_le _,start c hS (by omega) _⟩
  | succ k ih =>
    obtain ⟨p,hp⟩ := select_stage hc hF
    let _ := p.finite
    obtain ⟨t,h⟩ := Cluster.layer hm ht (p.retained.image (Block.index 0 m))
    have h₁ := h.budget.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (card_image_le.trans p.size)) _)
    have h₂ : Cluster.cost (j^3) t + k*(b*(j^3+j^3)) ≤ L := by
      rw [Nat.succ_mul] at hL
      omega
    have h₃ : Cluster.cost (j^3) t ≤ L := (Nat.le_add_right ..).trans h₂
    have h₄ := reduce hm hS h p.inside hp h₃
    have h₅ := Nat.le_of_succ_le hk
    obtain ⟨r,hr,hp'⟩ := ih (i := i+1) h₅ (by omega) p.sensed h.thick h₄ h₂
    have h₆ := c.fits hk hS
    have h₇ := c.fine hc h₅ h₄
    have h₈ : ∀ a ∈ t, Place m B j (j^3) a :=
      fun _ ha => c.place h₅ (subset_union_right.trans h₄) h₃ ha
    have h₉ : t.card ≤ L := (count (one_le_pow₀ c.first)).trans h₃
    refine ⟨r+2+3*t.card+1,?_,layer hc hF p h subset_union_left subset_union_right
      ⟨by omega,union_subset h₆ h₇⟩ h₈ hp'⟩
    rw [Nat.succ_mul k (3+3*L)]
    omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Route
end
