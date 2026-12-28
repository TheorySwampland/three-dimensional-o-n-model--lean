module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Compare.Witness
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Volume.Shift
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Volume.Witness

/-! The single-radius version. Only the ordinary comparison in the
specified window is used. In the separated lower estimate, the
axial value is retained until the final change of units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Shell

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram XY
open Scaling.Thermal Scaling.Thermal.Length
open Scaling.Collision.Fusion (A B)
open Scaling.Collision.Fusion.Estimate (far H)
open NonGaussian Scaling.Thermal.Length.Ratio
open Critical.Drop (axial)

theorem witnesses {ρ C : ℝ} (hρ : 0 ≤ ρ) (hh : ρ < 3) (hC : 1 ≤ C) :
    ∃ δ > (0:ℝ), ∃ a > (0:ℝ), ∃ N : ℕ, ∀ (β : Band) (j : ℕ), N ≤ j →
      let ν := XY.freeState (β:ℝ)
      let r := (2:ℕ)^j
      Charge.Regular (B ν) (-ρ) C r →
      a * (r:ℝ)^6 * (axial ν r * B ν r) ≤
        ∑ u ∈ box (5*r/2), ∑ v ∈ box (5*r/2), apart (δ * r) ν (far r) u v := by
  have hC' := zero_lt_one.trans_le hC
  obtain ⟨p⟩ := Compare.level hρ hh
  obtain ⟨δ,b,K,hδ,hb,hK,d,hp⟩ := Compare.patch_all hρ hh hC
  obtain ⟨t,P,hP,ht⟩ := Compare.charges p hρ hh hC hδ
  obtain ⟨e,he,hl⟩ := Compare.first_floor p hC'
  obtain ⟨a,ha,hf⟩ := Compare.force p (half_pos hδ) hb hK hP he
  refine ⟨δ,hδ,δ^2 * a / 2, by positivity, max t d, ?_⟩
  intro β j hj ν r hr
  have hn := Return.Active.band β
  have hr' : 0 < r := by unfold r; positivity
  obtain ⟨U,V,Y,hU,hV,hY,hs⟩ := hp β j ((le_max_right ..).trans hj) hr
  have hm : 0 < δ * (r:ℝ)^3 := by positivity
  obtain ⟨u₀,hu₀⟩ := Finset.card_pos.mp (Nat.cast_pos.mp (hm.trans_le hU))
  obtain ⟨v₀,hv₀⟩ := Finset.card_pos.mp (Nat.cast_pos.mp (hm.trans_le hV))
  have hsub := Critical.Cut.box_subset (show r ≤ 5*r/2 by omega)
  let x := far r
  have hA : 0 < axial ν r := hn.axial_pos r
  have hB : 0 < B ν r := hn.amplitude_pos r
  refine le_trans (le_of_eq ?_) (Diagonal.dense U V Y (box (5*r/2)) (apart (δ * r) ν x) hm
    (mul_pos ha (mul_pos hA hB)) hU hV hY
    (fun u hu => (hs u hu v₀ hv₀).1.left)
    (fun v hv => (hs u₀ hu₀ v hv).1.right)
    ((hs u₀ hu₀ v₀ hv₀).1.near.trans hsub)
    (apart_nonneg (in_band β.property).1.le (δ * r) x) ?_)
  · ring
  intro u hu v hv S hS hvol
  obtain ⟨hy,hbg⟩ := hs u hu v hv
  have hq := ht β j ((le_max_left ..).trans hj) hr x u v S (Diagonal.smaller hy hS)
    (Mark.outside hy.left).1 (Mark.outside hy.right).1
  have hz : δ/2 * (r:ℝ)^3 ≤ S.card := by linarith only [hvol]
  have hx (y : Site) (hy' : y ∈ S) : (r:ℝ) ≤ dist x y :=
    (Mark.outside (hsub (hy.near (hS hy')))).1
  rcases hf β r x u v S _ _ hr' hA hB (hS.trans hy.near) hz (hl β j hr)
      hx hq (fun y hy' => hbg y (hS hy')) with h|⟨y,hy',h⟩
  · exact Or.inl (by rw [apart, ite_eq_left hy.gap]; exact h)
  · rw [H, fourPoint_comm_right] at h
    exact Or.inr ⟨y,hy',by rw [apart, ite_eq_left (hy.gapLeft y (hS hy'))]; exact h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Shell
end
