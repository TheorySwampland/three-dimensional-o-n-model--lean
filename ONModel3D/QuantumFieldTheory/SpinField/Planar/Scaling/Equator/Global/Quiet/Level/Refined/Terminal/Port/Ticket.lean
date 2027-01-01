module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Port.Arc.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Cost.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Double
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Arc
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Cost
import Mathlib.Tactic.Positivity

/-! Specialize the common two-cut bound to an arbitrary terminal plan and the original rotated arc. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Port

open Set Real Filter
open Bow (Readout Listed Bounds)
open Latitude (belt)
open scoped Topology

variable {F : Readout} {t : ℝ × ℝ → ℝ} {D σ ε h w θ : ℝ}

structure Ticket (F : Readout) (t : ℝ × ℝ → ℝ) (D σ ε : ℝ) : Prop where
  const : 0 < D
  power : 0 < σ
  size : ε ∈ tiny
  pay : ∀ w ∈ Ioc (0:ℝ) ε, ∀ X Y : ℝ × ℝ → Set ℂ, Listed t X → Listed t Y →
    (∀ θ ∈ belt, Plan θ w (fun r => X (θ,r)) (fun r => Y (θ,r))) →
    Bounds (D*w^(1+σ)) (fun z => F z (Y z)-F z (X z))

theorem Ticket.small (g : Ticket F t D σ ε) (hw : w ∈ Ioc (0:ℝ) ε) :
    w ∈ tiny := ⟨hw.1,hw.2.trans g.size.2⟩

theorem Ticket.reverse (g : Ticket F t D σ ε) (hw : w ∈ Ioc (0:ℝ) ε)
    {X Y : ℝ × ℝ → Set ℂ} (hx : Listed t X) (hy : Listed t Y)
    (hp : ∀ θ ∈ belt, Plan θ w (fun r => X (θ,r)) (fun r => Y (θ,r))) :
    Bounds (D*w^(1+σ)) (fun z => F z (X z)-F z (Y z)) :=
  (g.pay w hw X Y hx hy hp).neg.congr (fun _ _ => (neg_sub ..).symm)

theorem ticket (g : Double F t) : ∃ D σ ε : ℝ, Ticket F t D σ ε := by
  obtain ⟨μ,hμ,D,hD,σ,hσ,b,hb,he⟩ := g 4 K (by norm_num [K]) 1 zero_lt_one
  have hh := (Cost.power_zero (sub_pos.mpr hμ.2)).eventually_le_const
    (show 0 < length by norm_num [length])
  obtain ⟨a,ha,hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hh
  let ε := min (a/2) (min b (1/10^16))
  refine ⟨D,σ,ε,hD,hσ,⟨lt_min (half_pos ha) (lt_min hb (by norm_num)),
    (min_le_right ..).trans (min_le_right ..)⟩,?_⟩
  intro w hw X Y hx hy hp
  have hw' : w < a := hw.2.trans_lt ((min_le_left ..).trans_lt (half_lt_self ha))
  have hw'' : w ≤ b := hw.2.trans ((min_le_right ..).trans (min_le_left ..))
  exact he w ⟨hw.1,hw''⟩ length (hu ⟨hw.1,hw'⟩) X Y hx hy fun θ ht => (hp θ ht).cuts ht

theorem Ticket.arc (g : Ticket F t D σ ε) : Terminal.Arc F t := by
  refine ⟨D,g.const,σ,g.power,ε,g.size.1,?_⟩
  intro w hw s hs
  exact g.pay w hw _ _ hs.2 hs.1 (fun _ ht => actual ht (g.small hw) s)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Port
end
