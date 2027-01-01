module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Local.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Counter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The enlarged unit cutoff permits a bounded normalized trial
without imposing any smallness on the remaining positive source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Distant

open Real Set Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource CompactSource Edge cut cut_zero expense)
open Equator.Quiet.Profile.Insertion.Frame (transferCost)
open Equator.Quiet.Profile.Insertion
open Equator.Quiet.Profile.Price (Paid Hole)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {F : Frame} {B d r u v w b M C a q l σ K H E x : ℝ} {z : Site}
    {f g ω : Point 2 → ℝ} {P : Pricing F.ν B} {T : Rate F.ν} {Y : Hole}

open Equator.Quiet.Profile.Insertion (cut_mem cut_one)

theorem trial (hB : 1 ≤ B) (hf : PositiveSource f B) (hd : d ∈ Ioc (0:ℝ) 1)
    (hs : ∀ y, dist y (F.position z) ≤ 4 → f y ≤ d)
    (hh : ∀ y, dist y (F.position z) ≤ 1 →
      |f y - f (F.position z)| ≤ d * dist y (F.position z)^σ)
    (hb : 34*b ≤ 1) :
    ∃ g, Dose F z f g B 1 d ∧ Cloud.Regular g (F.position z) σ 1 b := by
  let g := d⁻¹ • F.removed 1 z f
  have hp := hd.1
  have he (y) (hy : dist y (F.position z) ≤ 1) : f y = d*g y := by
    rw [dist_eq_norm] at hy
    rw [show g y = d⁻¹ * (f y * cut 1 (y-F.position z)) from rfl,cut_one one_pos hy,
      mul_one,mul_inv_cancel_left₀ hp.ne']
  have hm := hf.removed F 1 z
  have hg : PositiveSource g B := by
    refine ⟨⟨hm.integrable.smul d⁻¹,hm.compact.smul_left (f := fun _ => d⁻¹)⟩,fun y => ?_⟩
    change d⁻¹ * F.removed 1 z f y ∈ _
    refine ⟨mul_nonneg (inv_pos.mpr hp).le (hm.range y).1,le_trans ?_ hB⟩
    rw [inv_mul_le_iff₀ hp,mul_one,Frame.removed]
    rcases le_total (dist y (F.position z)) 4 with hy|hy
    · exact (mul_le_of_le_one_right (hf.range _).1 (cut_mem _ _).2).trans (hs y hy)
    rw [dist_eq_norm] at hy
    rw [cut_zero one_pos (by linarith only [hy] : 4*1 ≤ ‖y-F.position z‖),mul_zero]
    exact hp.le
  refine ⟨g,⟨hf,hg,hd,he⟩,fun y hy => ?_⟩
  have hv := hh y (hy.trans hb)
  rw [he y (hy.trans hb),he (F.position z) (by simp),← mul_sub,abs_mul,abs_of_pos hp] at hv
  rw [one_mul]
  exact le_of_mul_le_mul_left hv hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Distant
end
