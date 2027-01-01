module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Calibration.Entry
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! At bounded separation both magnetic points pay the source depth, up to one fixed constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Calibration

open Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Lattice (Window)
open Asymmetric (Decay vacuum)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {G : Primitive.Control}
    {A B M a q p D l m e K C δ R u v σ d H : ℝ} {w : Window} {c : Point 2}
    {z : Site} {f g ω : Point 2 → ℝ}
open Source.Cloud (leg)
open Source.Insertion (cov)
variable {r T U V X L : ℝ}
open Equator.Quiet.Profile.Price (Paid)
variable {b W k n : ℝ} {S : Shell F.ν B G}
open Equator.Quiet.Profile (Count)
open Equator.Quiet.Profile.Insertion (cut dyadicCost dyadicCost_ge)
open Source.Insertion (drift coefficient)
open Source.Distant (proximity proximity_price capacity capacity_pos bulk bulk_pos ball_price exterior_sum)
open scoped Classical
variable {ρ β η γ E P Z : ℝ} {x y : Point 2} {i : Fin 3} {J : Site → ℝ}
    {Y : Site → ℝ} {s : Finset Site}
open Moment.Trial (Budget Length SourceData schedule stage hole source_zero coupled regular)
open Source.Expansion (affine)
variable {j : Site}
variable {R₀ C₀ : ℝ}
variable (h : Entry F S w M a q p D l m e K β ρ L c x ω g)

def inflation := (1+reach)^(17/4:ℝ)

theorem inflation_pos : 0 < inflation :=
  rpow_pos_of_pos (add_pos zero_lt_one reach_pos) _

theorem central_depth (hy : ‖y‖ ≤ reach) (c : Point 2) :
    depth (y-c)^(-(17/4:ℝ)) ≤ inflation * depth c^(-(17/4:ℝ)) := by
  have he := distance c y
  have hl := depth_one (y-c)
  have h₀ : depth c ≤ (1+reach)*depth (y-c) := by nlinarith only [he,hl,hy,reach_pos]
  have hp := rpow_le_rpow (depth_pos _).le h₀ (by norm_num : (0:ℝ) ≤ 17/4)
  have h₁ := depth_pos (y-c)
  have h₂ := depth_pos c
  rw [mul_rpow (add_pos zero_lt_one reach_pos).le h₁.le] at hp
  rw [rpow_neg h₁.le,rpow_neg h₂.le,← div_eq_mul_inv,inv_le_iff_one_le_mul₀ (by positivity),
    div_mul_eq_mul_div,one_le_div (by positivity)]
  exact hp

def mark (F : Frame) (w : Window) (a : ℝ) (ω g : Point 2 → ℝ) (y : Point 2) :=
  Source.Insertion.drift F.ν (F.t+ω y)/a * value F w ω y * g y

include h

theorem Entry.mark_near (hb : exp 2 ≤ b) (hr : reach ≤ b) (j : Site)
    (hj : ‖F.position j‖ ≤ 4*w.L) (hu : ‖F.position j‖ ≤ reach) :
    |mark F w a ω g (F.position j)| ≤
      D*(span b ρ p (depth c))^12*(amplitude K ρ L*(inflation*depth c^(-(17/4:ℝ)))) := by
  have hx := span_le (reach_one.trans hr) h.budget.1 h.limits.unit (depth_one c)
  have ht := h.drift_at j hj hb ((hu.trans hr).trans hx)
  have he := (amplitude_le h.law h.shape h.limits w (F.position j)).trans
    (mul_le_mul_of_nonneg_left (central_depth hu c)
      (amplitude_pos h.law.price.1 h.limits.unit.1 h.limits.size).le)
  rw [mark,abs_mul,abs_mul]
  exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (h.test.bounded _)).trans (mul_le_mul ht he (abs_nonneg _) ((abs_nonneg _).trans ht))

theorem Entry.inner_value (hb : exp 2 ≤ b) (hr : reach ≤ b)
    (hu : ∀ R ≥ b, Budget S D (Chart.price K) R)
    (hz : w.a ≤ ‖F.position z‖) (hv : ‖F.position z‖ ≤ 4*w.L)
    (he : ‖F.position z‖ ≤ reach) :
    |delta F w a (value F w ω) ω g z| ≤
      (2*D*amplitude K ρ L*inflation*joint S*(span b ρ p (depth c))^30*
        depth c^(-(17/4:ℝ)))*(inner F z)^(-(31/8:ℝ)) := by
  have hx := span_le (reach_one.trans hr) h.budget.1 h.limits.unit (depth_one c)
  have ha := h.mark_near hb hr 0 (by rw [Frame.position_zero,norm_zero]; have := h.limit; positivity)
    (by rw [Frame.position_zero,norm_zero]; exact reach_pos.le)
  rw [Frame.position_zero] at ha
  have hc := h.mark_near hb hr z hv he
  obtain ⟨h₁,h₂⟩ := pair_bound h.packet h.weight.le (Chart.price_pos h.law.price.1).le h.slow
    h.data (hu _ hx) (h.length hb) hz hv ((he.trans hr).trans hx)
  unfold delta
  refine (abs_add_le ..).trans ?_
  rw [abs_mul (Source.Insertion.drift _ _ / _ * _ * _),
    abs_mul (Source.Insertion.drift _ _ / _ * _ * _)]
  exact (add_le_add (mul_le_mul ha h₁ (abs_nonneg _) ((abs_nonneg _).trans ha))
    (mul_le_mul hc h₂ (abs_nonneg _) ((abs_nonneg _).trans hc))).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Calibration
end
