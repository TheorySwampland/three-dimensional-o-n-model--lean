module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Spot.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Grid.Comparison
import Mathlib.Tactic.Ring

/-! Bound each deposited lattice coefficient at a point visible to the sensor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Spot

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut_mem cut_one)
open Source.Motion (D D_pos)
open Source.Lattice (chartDecay chartDecay_pos Window)
open QFTInfra.Foundation (Point radius)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Frame} {w : Window}
    {s t E B C R d h : ℝ} {x y c : Point 2}

variable {i k : Site}


open Equator.Quiet.Profile.Insertion.Frame (site_error cellUnit_pos)

theorem Setup.deposit (p : Setup F w t R d) (hb : Optics.Constants F.ν B)
    (g : Optics.Range E s) (hy : ‖move t c y-x‖ ≤ d*(1+‖x‖)) :
    |F.cellUnit * Single.field F w t s c y -
      Grid.scale F.ν (F.t+t) * front hb.free (F.t+t) g.pos.le p.radius_pos x| ≤
      Grid.scale F.ν (F.t+t) * (price B E*d) * ((1+‖x‖)^3)⁻¹ := by
  have hu := cutoff (cut_mem w.f (y+c)) (mask_mem R x) ⟨p.small.1.le,p.small.2⟩
    p.ratio_mem (p.cut hy)
  have hh := compare hb g ⟨p.small.1.le,p.small.2⟩ hy (F.t+t) hu.1 hu.2
  have he : F.cellUnit * Single.field F w t s c y =
      Grid.scale F.ν (F.t+t) * (ratio (F.t+t)^3*Single.window w c y *
        gain F.ν (F.t+t) (chord s (move t c y))) := by
    rw [field_factor F w t g.pos,← mul_assoc,← mul_assoc,
      mul_right_comm F.cellUnit,unit_factor]
    ring
  rw [he,← mul_sub,abs_mul,abs_of_pos (Grid.scale_pos ..),mul_assoc (Grid.scale ..)]
  refine mul_le_mul_of_nonneg_left ?_ (Grid.scale_pos ..).le
  rw [front_apply,mul_comm (gain F.ν (F.t+t) (chord s x))]
  exact hh

theorem Setup.site (p : Setup F w t R d) (hb : Optics.Constants F.ν B)
    (g : Optics.Range E s) (hx : ‖move t c x‖ ≤ d/2)
    (hi : dist (F.position i) x ≤ F.ρ + exp (-F.t))
    (hf : Integrable (Single.field F w t s c)) (k : Site) :
    |Grid.shifted (F.site (Single.field F w t s c)) i k -
      Grid.coeff F.ν (F.t+t) (front hb.free (F.t+t) g.pos.le p.radius_pos) k| ≤
      Grid.scale F.ν (F.t+t) * (price B E*d) * Grid.decay (Equator.Quiet.Profile.width (F.t+t)) k := by
  let v := Grid.coeff F.ν (F.t+t) (front hb.free (F.t+t) g.pos.le p.radius_pos) k
  let ε := Grid.scale F.ν (F.t+t) * (price B E*d) *
    Grid.decay (Equator.Quiet.Profile.width (F.t+t)) k
  have hp := F.cellUnit_pos
  have he : ∀ y, dist (F.position (i+k)) y ≤ F.ρ + exp (-F.t) →
      |Single.field F w t s c y-v/F.cellUnit| ≤ ε/F.cellUnit := by
    intro y hy
    rw [le_div_iff₀ hp,show |Single.field F w t s c y - v/F.cellUnit| * F.cellUnit =
      |(Single.field F w t s c y - v/F.cellUnit) * F.cellUnit| by rw [abs_mul,abs_of_pos hp]]
    have hh := p.deposit hb g (p.near hx hi hy)
    rw [Grid.loc_norm,mul_comm F.cellUnit] at hh
    rw [sub_mul,div_mul_cancel₀ _ hp.ne']
    exact hh
  have ha := site_error p.smooth hf he
  rw [div_mul_cancel₀ _ hp.ne',div_mul_cancel₀ _ hp.ne'] at ha
  exact ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Spot
end
