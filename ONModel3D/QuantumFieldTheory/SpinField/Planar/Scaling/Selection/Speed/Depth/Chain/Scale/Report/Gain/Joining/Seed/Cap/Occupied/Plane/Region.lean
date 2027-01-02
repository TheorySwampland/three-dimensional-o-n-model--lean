module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Clear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Exterior.Domain
import Mathlib.Tactic.Linarith

/-! Every assembled item retains its own full protected radius beyond the fixed deleted ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane

open Network Network.Flow MeasureTheory Critical Spherical
open QFTInfra.Foundation (Point)
open Mark.Tree (nodes mem_nodes nodes_join)
open Letter.Period.Magnetic.Placement (Layout stack place inside_place)
open Mixed (Graph)
open Projection.Registration (Model)
open Lens (View Away)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {u b B d : ℝ} {c : Point 2}
    {w z : Network.Flow.Family} {M : Projection.Registration.Model F}
    {r U : ℝ} {v : View F c r}

theorem displacement {x : Point 2} {s : ℝ} (hd : 0 < d) (hs : 0 ≤ s)
    (h : ∀ y, ‖y-x‖ ≤ s → d ≤ ‖y-c‖) : d+s ≤ ‖x-c‖ := by
  have hl : s < ‖x-c‖ := by
    by_contra! hh
    have hz := h c ((norm_sub_rev ..).trans_le hh)
    rw [sub_self,norm_zero] at hz
    exact hd.not_ge hz
  have hp := hs.trans_lt hl
  let a := s / ‖x-c‖
  have h₀ : 0 ≤ a := div_nonneg hs hp.le
  have h₁ : a ≤ 1 := (div_le_one hp).mpr hl.le
  have he : a * ‖x-c‖ = s := div_mul_cancel₀ _ hp.ne'
  have hx : ‖(x - a • (x-c))-x‖ ≤ s := by
    rw [sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul_of_nonneg h₀,he]
  have ht := h _ hx
  have hy : x-a • (x-c)-c = (1-a) • (x-c) := by rw [sub_smul,one_smul,sub_right_comm]
  rw [hy,norm_smul_of_nonneg (sub_nonneg.mpr h₁),
    sub_mul,one_mul,he] at ht
  exact le_sub_iff_add_le.mp ht

theorem retained_clear {D : Set (Point 2)} {n : ℕ} {L : Layout G u b n}
    (hA : 1 ≤ G.protect) (hd : 0 < d) (hD : ∀ x ∈ D, d ≤ ‖x-c‖)
    (hL : Occupied.Exterior.Inside D B L) (x : Fin n → Slot.Local G u) :
    Clear G c d (L.assemble x).val := by
  refine stack_clear (w := L.families x) fun i => ?_
  intro j
  have h₀ : ‖((L.families x i).2 j).center - L.center i‖ +
      G.protect * ((L.families x i).2 j).last G.ratio.val < (L.scale i).val*u :=
    inside_place (x i).property (L.center i) (L.scale i) j
  have hp := ((L.families x i).2 j).last_pos G.ratio_ge
  have hs := (add_nonneg (norm_nonneg _) (mul_pos (zero_lt_one.trans_le hA) hp).le).trans h₀.le
  have he := displacement (x := L.center i) hd hs (fun y hy => hD y (hL.points i y hy))
  change d + G.protect * ((L.families x i).2 j).last G.ratio.val ≤
    ‖((L.families x i).2 j).center - c‖
  have ht := norm_sub_le_norm_sub_add_norm_sub (L.center i) ((L.families x i).2 j).center c
  rw [norm_sub_rev (L.center i) ((L.families x i).2 j).center] at ht
  linarith only [he,h₀,ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane
end
