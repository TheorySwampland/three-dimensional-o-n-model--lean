module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Push.Network
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Push.Move

/-! Regroup all fine marks over the output word. Only offsets read by
the private channel can survive after marginalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Push

open Reference MeasureTheory Meet.Reading
open scoped RealInnerProductSpace Classical

variable {A : Type} [Fintype A]

open Stress
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report
open Meet
open Finset

variable {m : ℕ} {K : Channel (width m) A}
    {W : Reader A} {Δ : ℝ} {S : Finset Site} {V : Field 2 → A → ℝ} {H : Field 2 → ℝ}

theorem central_address (K : Channel (width m) A) (hs : 0 ∈ S) (j : ↥K.cell) :
    (K.address (⟨0,hs⟩ : ↥S) j).val = j.val := by
  change width m • (0 : Site) + j.val = _
  rw [smul_zero,zero_add]

theorem marks (hc : Mixing.Interior K) (hs : 0 ∈ S) (W : Reader A)
    (V : Field 2 → A → ℝ) (y : ↥(K.support S) → A) (ω : Field 2) :
    ∑ d ∈ box m, mark W V (K.support S) y d ω =
      ∑ j : ↥K.cell, V (ω.comp (Reference.translate j.val)) (y (K.address (⟨0,hs⟩ : ↥S) j)) /
        (W.sensor.read ω j.val).mass (y (K.address (⟨0,hs⟩ : ↥S) j)) := by
  have he : K.cell ⊆ box m := fun _ ha => (Terminal.cell hc ⟨_,ha⟩).property
  rw [← sum_subset he (f := fun d => mark W V (K.support S) y d ω) ?_,
    ← sum_attach K.cell]
  · exact sum_congr rfl fun j _ => by
      have hj : j.val ∈ K.support S := (offset hc hs (Terminal.cell hc j)).mpr j.property
      rw [mark,dite_eq_left hj,show (⟨j.val,hj⟩ : ↥(K.support S)) =
        K.address (⟨0,hs⟩ : ↥S) j from Subtype.ext (central_address K hs j).symm]
  intro u hu hn
  exact dite_eq_right (mt (offset hc hs ⟨u,hu⟩).mp hn)

theorem moved_sum (hc : Mixing.Interior K) (hs : 0 ∈ S) (W : Reader A)
    (H : Field 2 → ℝ) (V : Field 2 → A → ℝ) (Δ : ℝ)
    (y : ↥(K.support S) → A) (ω : Field 2) :
    ∑ d ∈ box m, moved W H V (K.support S) y d (Sensor.D Δ m ω) =
      (blockField Δ m H ω + ∑ j : ↥K.cell,
        V (child Δ m ω j.val) (unpack hc S y ⟨0,hs⟩ j) /
          (cells K W Δ S ω ⟨0,hs⟩ j).mass (unpack hc S y ⟨0,hs⟩ j)) *
          probability W (K.support S) y (Sensor.D Δ m ω) := by
  unfold moved
  rw [← sum_mul,sum_add_distrib,marks hc hs]
  refine congrArg (· * _) (congrArg₂ (· + ·) ?_ ?_)
  · exact (sum_attach (box m) (fun d => H (child Δ m ω d))).symm
  refine sum_congr rfl fun j _ => ?_
  unfold cells
  rw [central_address K hs]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Push
end
