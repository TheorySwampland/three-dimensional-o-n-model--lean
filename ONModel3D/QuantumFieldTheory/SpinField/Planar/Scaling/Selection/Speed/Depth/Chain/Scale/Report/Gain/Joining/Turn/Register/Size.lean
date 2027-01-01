module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Mark

/-! Changing a short object's chosen site leaves its charge unchanged.
The bound on all occupied parents holds before averaging. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

open Finset
open Precision.Count (Connected)
open Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos)
open Acceleration
open Acceleration.Register (Packet support size span region)
open scoped Classical

variable {X Y Z : Finset Site} {x y z : Site} {H r u δ : ℝ} {m k n : ℕ}
    {D E : Finset (Finset Site)}


theorem title_card (m : ℕ) (a : Mark D) (X : Finset Site) :
    (title m a X).card = (Register.title m X).card := by
  simp only [title,Register.title]
  split
  · rw [card_singleton,card_singleton]
  rfl

theorem small (h : Connected H X) (hH : 0 ≤ H) (hb : 54*H ≤ width m)
    (hX : 2 ≤ X.card) (a : Mark D) : 2*(title m a X).card ≤ X.card := by
  rw [title_card]
  exact Register.title_card h hH hb hX

theorem output_card (a : Mark D) (h : Packet H D) (hH : 0 ≤ H) (hb : 54*H ≤ width m) :
    2*(output m a).card ≤ D.card + size D := by
  have he (X) (hX : X ∈ D) : 2*(title m a X).card ≤ 1+X.card := by
    have hh := h.connected X hX
    rcases le_or_gt 2 X.card with hk|hk
    · exact (small hh hH hb hk a).trans (Nat.le_add_left _ _)
    have hp := card_pos.mpr hh.1
    rw [title,ite_eq_left (by omega),card_singleton]
    omega
  refine (Nat.mul_le_mul_left 2 (card_biUnion_le (s := D) (t := title m a))).trans ?_
  rw [Finset.mul_sum]
  refine (sum_le_sum he).trans_eq ?_
  simp [size,sum_add_distrib]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
