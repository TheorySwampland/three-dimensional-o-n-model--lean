module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Cluster
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Window.Fixed

/-! No new integral ancestor is created on either projection. The two
rows of the fixed test use the very same common length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open Finset
open scoped Classical
open Frontier.Letter.Physical (indexDecidable stopDecidable)
open Frontier.Letter.Physical.Window (chosen region send send_level send_member)
open Frontier.Letter.Physical.Ancestor (names)
open Shield.Lattice (Space size size_pos size_later point point_eq locate axis_dist lattice_gap)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos index)
attribute [local instance 2000] indexDecidable stopDecidable

variable {m N ℓ j k n l d : ℕ} {L R : Experiment.Layout m} {Λ : Finset Site}
    (h : Experiment.Extends (region L Λ) R n) {S : Finset R.Index} {x : L.Index}

theorem shift_names (hl : n+1 ≤ l) :
    (names L ℓ (l-(n+1)) (chosen (L := region L Λ) h S)).card ≤ (names R ℓ l S).card := by
  let add : ℕ × Site → ℕ × Site := fun p => (n+1+p.1,p.2)
  have hi : Function.Injective add := by
    rintro ⟨a,b⟩ ⟨c,d⟩ he
    have h₁ : n+1+a = n+1+c := congrArg Prod.fst he
    have h₂ : b = d := congrArg Prod.snd he
    exact Prod.ext (Nat.add_left_cancel h₁) h₂
  rw [← card_image_of_injective _ hi]
  refine card_le_card (image_subset_iff.mpr ?_)
  intro y hy
  obtain ⟨x,hx,hy⟩ := mem_biUnion.mp hy
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  obtain ⟨ha,hb⟩ := mem_Icc.mp hj
  refine mem_biUnion.mpr ⟨send h x,send_member h hx,mem_image.mpr
    ⟨n+1+j,mem_Icc.mpr ⟨?_,by omega⟩,?_⟩⟩
  · rw [send_level h hx]
    exact Nat.add_le_add_left ha _
  exact Prod.ext rfl (shift_address (ℓ := ℓ) h hl hx j)

theorem shift (hn : n+1 ≤ N) (hl : n+1 ≤ l) (hc : Cluster R ℓ N S l) :
    Cluster L ℓ (N-(n+1)) (chosen (L := region L Λ) h S) (l-(n+1)) ∧
      (names L ℓ (l-(n+1)) (chosen (L := region L Λ) h S)).card ≤ (names R ℓ l S).card := by
  refine ⟨⟨?_,?_⟩,shift_names h hl⟩
  · intro x hx
    have hh := hc.levels _ (send_member h hx)
    rw [send_level h hx] at hh
    omega
  intro x hx y hy
  have hh := hc.diameter _ (send_member h hx) _ (send_member h hy)
  rw [shift_point h hn hx,shift_point h hn hy] at hh
  rw [← shift_size hn,Nat.add_sub_of_le hl]
  exact hh

open Frontier.Letter.Physical.Window (bridge)

variable {V : Finset ((region L Λ).grow (k+1)).Index}

theorem lower (hi : j < k) (hn : k ≤ N) (hl : k+2 ≤ l)
    (hc : Cluster ((region L Λ).grow (k+1)) ℓ N V l) :
    let A := chosen (L := region (L.grow (j+1)) Λ) (bridge L Λ hi) V
    Cluster (L.grow (j+1)) ℓ (N-(k-j)) A (l-(k-j)) ∧
      (names (L.grow (j+1)) ℓ (l-(k-j)) A).card ≤
        (names ((region L Λ).grow (k+1)) ℓ l V).card := by
  have hh := Zoom.shift (L := L.grow (j+1)) (Λ := Λ) (bridge L Λ hi) (by omega) (by omega) hc
  rw [show k-j-1+1 = k-j by omega] at hh
  exact hh

theorem upper (hn : k+1 ≤ N) (hl : k+2 ≤ l)
    (hc : Cluster ((region L Λ).grow (k+1)) ℓ N V l) :
    let A := chosen (L := region L Λ) ((region L Λ).embedding k) V
    Cluster L ℓ (N-(k+1)) A (l-(k+1)) ∧
      (names L ℓ (l-(k+1)) A).card ≤
        (names ((region L Λ).grow (k+1)) ℓ l V).card :=
  Zoom.shift (L := L) (Λ := Λ) ((region L Λ).embedding k) hn (by omega) hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
