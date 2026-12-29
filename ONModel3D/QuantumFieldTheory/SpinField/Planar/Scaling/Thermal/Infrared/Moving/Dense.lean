module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Nest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import Mathlib.Tactic.Linarith

/-! A smooth interior word shrunk by one half is read from outside
the unit cube. Its clipped readings separate every finite spectral band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving

open Filter
open scoped Topology InnerProductSpace

open Critical Critical.Interaction MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Stress (ConformalLaw magneticExtension)
open Stress.Shear
open Stress.Shear.Net (localSpace)
open Stress.Shear.Net.Window (Atom Interior placed reflected radial)
open Stress.Multiple.Expansion.Window (Block)
open Stress.Shear.Positive (Magnetic)
open Stress.Insertion.Radial (BoundedOrbit flow)
open Planar.Recovery.Layer.Match.Sphere (unit)
open Planar.Recovery.Layer.Match.Sphere renaming Row → Reading
open Uniqueness.Rank.Radial.Wall (RealizesRow)

variable {μ : FieldLaw 2} {K : Kernel 2} {Δ : ℝ} {X Y : Reading}

open Stress.Multiple.Expansion.Window (Word Table placed_window kelvin_acts)
open Stress.Shear.Net.Window (interior_of_valid radial_eq)
open Stress.Insertion.Radial (flow_symm band_restore Band)
open Planar.Recovery.Layer.Match.Sphere (scale_support)
open Uniqueness.Rank.Radial.Projection (Separates)
open Correlation (tick_unit tick)

theorem far_inverted {a : Block} (ha : a.good) (hb : ∀ j, ∀ x ∈ tsupport ⇑(a.f j),
    Critical.Interaction.radius x < 1/2) (Δ : ℝ) : Remote (a.invert Δ) := by
  refine ⟨(ha.invert Δ).compact,fun i y hy => ?_⟩
  obtain ⟨x,hx,rfl⟩ := (kelvin_acts Δ).support (ha i) hy
  have h₁ : 2 < Critical.Interaction.radius (UniqueCFT.Kelvin.inv x) := by
    have he : Critical.Interaction.radius (UniqueCFT.Kelvin.inv x) = (Critical.Interaction.radius x)⁻¹ :=
      UniqueCFT.Kelvin.radius_inv ((ha i).nonzero hx)
    rw [he]
    rw [← one_div,lt_div_iff₀ (Collision.radius_pos ((ha i).nonzero hx))]
    linarith only [hb i x hx]
  change 1 < ‖UniqueCFT.Kelvin.inv x‖
  linarith only [h₁,Collision.Ring.radius_le_two_norm (UniqueCFT.Kelvin.inv x)]

theorem remote_word (w : Word) (Δ : ℝ) {s : Spacing} (hs : s.val ≤ 1/2) :
    Remote ((w.block.place Δ s 0).invert Δ) := by
  have hw : (w.block.place Δ s 0).valid :=
    Uniqueness.Rank.Radial.Wall.Read.scale_valid
      (Table.ofWords_valid (fun _ : Unit => w) (fun _ => 1)) Δ (by linarith) ()
  refine far_inverted hw.good ?_ Δ
  intro i y hy
  obtain ⟨x,hx,rfl⟩ := scale_support Δ s (w.valid.compact i) hy
  rw [Stress.Geometry.interaction_radius,Stress.Geometry.radius_smul s.property.le]
  exact (mul_lt_of_lt_one_right s.property (w.valid.inside i x hx).2).trans_le hs

theorem Chart.approximate (h : Chart μ K Δ) (w : Word) {s : Spacing}
    (hs : s.val ≤ 1/2) {ε : ℝ} (he : 0 < ε) :
    ∃ A : Test, ‖h.image A - flow (magneticExtension K) Δ s.val (radial K Δ w.block)‖ < ε := by
  have hp : s.val ≤ 1 := hs.trans (by norm_num)
  have hv : (w.block.place Δ s 0).valid :=
    Uniqueness.Rank.Radial.Wall.Read.scale_valid (Table.ofWords_valid
      (fun _ : Unit => w) (fun _ => 1)) Δ hp ()
  let b := remote_word w Δ hs
  obtain ⟨t,ht,hc⟩ := ((eventually_gt_atTop (0:ℝ)).and (b.close h he)).exists
  have hh := hc ht
  have hq : radial K Δ (w.block.place Δ s 0) =
      flow (magneticExtension K) Δ s.val (radial K Δ w.block) := by
    rw [radial_eq h.conformal hv,radial_eq h.conformal (show w.block.valid from w.valid)]
    exact placed_window h.conformal h.bounded hp w.l w.valid
  rw [Block.invert_twice hv.good,hq] at hh
  exact ⟨_,hh⟩

theorem Chart.separates (h : Chart μ K Δ) (J : ℝ) :
    Separates (Stress.Insertion.Radial.Band (magneticExtension K) Δ J) h.image := by
  intro y hy hz
  let s := beat 1
  have hs : s.val ≤ 1/2 := by change tick 1 ≤ 1/2; norm_num [tick]
  have h₀ : flow (magneticExtension K) Δ s.val y = 0 := by
    apply Chart.same h.conformal
    intro w
    rw [inner_zero_left,flow_symm h.conformal h.bounded (show Stress.Insertion.Radial.UnitRadius s.val from tick_unit 1),real_inner_comm]
    let x := flow (magneticExtension K) Δ s.val (radial K Δ w.block)
    by_contra hh
    have he : 0 < |⟪x,y⟫_ℝ| / (‖y‖+1) := div_pos (abs_pos.mpr hh) (by positivity)
    obtain ⟨A,hA⟩ := h.approximate w hs he
    have hb := (abs_real_inner_le_norm (h.image A-x) y).trans_lt
      ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_right hA (by positivity : 0 < ‖y‖+1)))
    rw [inner_sub_left,hz,zero_sub,abs_neg,div_mul_cancel₀ _ (by positivity)] at hb
    exact lt_irrefl _ hb
  obtain ⟨x,-,hx,-⟩ := band_restore h.conformal h.bounded hy (tick_unit 1)
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  exact (congrArg (fun v => ⟪v,y⟫_ℝ) hx).symm.trans (by
    rw [flow_symm h.conformal h.bounded (tick_unit 1)]
    change ⟪x,flow (magneticExtension K) Δ s.val y⟫_ℝ = _
    rw [h₀,inner_zero_right])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving
end
