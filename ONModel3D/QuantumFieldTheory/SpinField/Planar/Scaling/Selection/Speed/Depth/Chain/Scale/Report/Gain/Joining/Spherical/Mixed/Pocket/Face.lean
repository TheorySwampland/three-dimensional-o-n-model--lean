module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket.Angle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Charge the face chart in the original physical scale. The
coefficient of the gap is independent of the chosen containing cap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open QFTInfra.Foundation (radius)
open Atlas.Gap (outerCost)
variable {z w : Atlas.Space} {s B A d : ℝ} {g : Graph}
    (hc : g.Cap B (A*s) w) (hf : 1 ≤ dist w (-z)) (ht : A*s ≤ 1/8)

include hc hf ht in
theorem spread (hz : ‖z‖ = 1) (hB : 1 ≤ B) (hr : 0 < A*s) :
    breadth B (g.place z).2 ≤ 12*(A*s) := by
  refine breadth_le (by positivity) (fun i => ?_) fun i j => ?_
  · have he := mul_le_mul_of_nonneg_right (slopes hc hf ht hz hB i i)
      (((g.place z).2 i).last_pos hB).le
    erw [← sq,mul_assoc,g.slope_scale z B i,one_mul] at he
    linarith only [he,hr,(hc i).2]
  have he := mul_le_mul_of_nonneg_right (slopes hc hf ht hz hB i j)
    (show 0 ≤ QFTInfra.Foundation.radius (((g.place z).2 i).center - ((g.place z).2 j).center) from
      Real.sqrt_nonneg _)
  erw [mul_assoc,(pole_safe hc hf ht).chord hB hz i j,one_mul] at he
  linarith only [he,dist_triangle_right (g.point i) (g.point j) w,(hc i).1,(hc j).1]

def face_tail (A : ℝ) := 1000 * (outerCost * A^3 * Real.log (12*A))

include hc hf ht in
theorem face_gap (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hB : 1 ≤ B)
    (hA : 1 ≤ A) (hs : 0 < s) :
    gaps (g.place z).2 (breadth B (g.place z).2) ≤ 2048*g.gap s + face_tail A := by
  have hh := le_mul_of_one_le_left hs.le hA
  have he : Atlas.chart z ∘ (fun i : Fin g.word.1 => ((g.place z).2 i).center) = g.point :=
    funext ((pole_safe hc hf ht).chart hB hz)
  have hu := face_area (x := fun i : Fin g.word.1 => ((g.place z).2 i).center)
    (t := fun i => ((g.place z).2 i).first) hz (face_radius hc hf ht hz hB) g.initial_pos
    (fun i => (g.place_initial z i).symm.trans_le
      (mul_le_of_le_one_left ((g.place z).2 i).first_pos.le (Atlas.unit_le _)))
    (show 12*(A*s) ≤ 3/2 from by linarith only [ht])
  rw [he] at hu
  have hd := extend_offset hw hA (fun i => (hc i).1) g.initial_pos hs
    (show s ≤ 12*(A*s) by linarith only [hh,hs])
  rw [← mul_assoc (12:ℝ) A s,mul_div_cancel_right₀ _ hs.ne',mul_assoc (12:ℝ) A s] at hd
  refine (omega_mono (fun i => ((g.place z).2 i).first_pos)
    (spread hc hf ht hz hB (hs.trans_le hh))).trans (hu.trans ?_)
  unfold Graph.gap face_tail
  linarith only [hd,Atlas.Gap.nonneg g.point g.initialScale s]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket
end

/-! The face chart can remain fixed while its local center moves.
The allowance depends only on the ratio to the cell size. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical
open Network Mixed.Terminal
open Speed.Depth.Radial.Magnetic.Word
open QFTInfra.Foundation (radius)
open Real (exp)
variable {g : Graph} {z w : Atlas.Space}
  {K C H B d s η a r : ℝ} {A T : Section}
  {κ J E : Type} [Fintype κ] [CommRing J] [Algebra ℝ J] [SeminormedAddCommGroup E]
  {b : Book κ} {L : Space J →ₗ[J] J} {D : Module.End J (κ → J)}
  {F : Frame κ} {χ : J →+ E} {x y : Space J} {i j : Fin g.word.1}
  {ι : Type} {I : Finset ι} {f : ι → Fin g.word.1}


variable {M P δ : ℝ} {u : Sphere} {n k : ℕ} {v : Family}
open Network.Volume (unitVolume)

open Real (log)
open Atlas.Gap (outerCost)
variable {V ε T₀ : ℝ} [NormedSpace ℝ E]

local notation "Amt" => enough F K M C H P a δ
local notation "Inv" => Cost b L D F χ w K C H M a P δ

open Projection.Registration (Model)
variable {I₀ : Type} {p : I₀ → Atlas.Space} {S : Finset I₀} {m : Model F}

local notation "amt" => itemCost F K M C H P a δ ε (stretchBy m K)
local notation "profile" => (amt)^(Sigma.fst g.word) * a^count (Sigma.snd g.word) *
  exp (ε*count (Sigma.snd g.word) + δ*surface K*g.gap s)
local notation "pole" => Graph.chosen m.guard F.ratio.val g


theorem face_price {J₀ : ℝ} (h : m.Valid p s S g) (hs : 0 < s) (hm : m.radius*s ≤ 1)
    (hc : g.Cap F.ratio.val (J₀*s) z) (hu : m.guard*(J₀*s) ≤ 1/8)
    (hJ : 1 ≤ J₀) (ht : J₀*s ≤ 1/8) (hz : ‖z‖ = 1) (hf : 1 ≤ dist z (-w))
    (hε : 0 < ε) (c : Inv) :
    ‖χ (g.value w b L D F)‖ ≤ farCost K P δ (face_tail J₀) * (profile) := by
  have hd : 0 ≤ m.guard := zero_le_one.trans m.guard_pos
  have he : g.Clearance (m.guard/2) F.ratio.val w := by
    intro i
    have ha := (mul_le_mul_of_nonneg_left (hc i).2 hd).trans hu
    linarith only [ha,pole_margin hc hf ht i]
  rw [← mul_assoc (farCost ..),← mul_assoc (farCost ..)]
  exact upper_price ⟨c.fit,c.norm,he,h.2.2.1,h.2.1,m.spacing⟩
    (registered h hs hm c.width_pos) c hs (stretch_one m c.width_pos) hε
    (face_gap hc hf ht c.norm hz F.ratio_ge hJ hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket
end
