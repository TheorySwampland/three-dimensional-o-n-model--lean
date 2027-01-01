module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Calibration.Inner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Calibration.Exterior
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Both correction terms are bounded by the same power of the source depth and the smaller distance. -/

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

def lever (D ρ p β d R : ℝ) := Chart.ceiling D ρ p * (2*d*R)^(β/2)

theorem position_bound (h : reach ≤ ‖F.position z‖) (c : Point 2) :
    depth c ≤ 2*depth c*proximity F c z ∧
    depth (F.position z-c) ≤ 2*depth c*proximity F c z := by
  have h₀ : 1 ≤ proximity F c z := proximity_one h c
  have h₁ := depth_one c
  have h₂ : depth c ≤ 2*depth c*proximity F c z := by nlinarith only [h₀,h₁]
  refine ⟨h₂,?_⟩
  have h₃ := Distance.first (F.position z) c
  rw [proximity,dist_eq_norm]
  change _ ≤ 2*depth c*min ‖F.position z‖ (depth (F.position z-c))
  rcases le_total ‖F.position z‖ (depth (F.position z-c)) with h'|h'
  · rw [min_eq_left h']
    have hh := reach_one.trans h
    nlinarith only [hh,h₁,h₃]
  rw [min_eq_right h']
  have hh := depth_one (F.position z-c)
  nlinarith only [hh,h₁]

include h

theorem Entry.lever_bound (hz : reach ≤ ‖F.position z‖)
    (hu : ‖F.position z‖ ≤ 4*w.L) (j : Site) (hj : j ∈ ({0,z} : Finset Site)) :
    let R := lever D ρ p β (depth c) (proximity F c z)
    1 ≤ R ∧ |F.correction 1 j ω| ≤ R*a ∧
    |mark F w a ω g (F.position j)| ≤ R*amplitude K ρ L*depth (F.position j-c)^(-(17/4:ℝ)) := by
  intro R
  have hw := position_bound hz c
  have h₁ : ‖F.position j‖ ≤ 4*w.L ∧
      depth (F.position j-c) ≤ 2*depth c*proximity F c z := by
    rcases Finset.mem_insert.mp hj with rfl|hh
    · rw [Frame.position_zero,norm_zero,zero_sub]
      have he : depth (-c) = depth c := by rw [depth,depth,norm_neg]
      rw [he]
      exact ⟨(norm_nonneg _).trans hu,hw.1⟩
    rw [Finset.mem_singleton.mp hh]
    exact ⟨hu,hw.2⟩
  have hh := Chart.field h.packet h.shape h.limits h.widths h.step h.thin
    (show β ∈ Ioc (0:ℝ) (1/2) from ⟨h.rate.1,h.rate.2.trans (by norm_num)⟩) h.absorb
  have he : Chart.ceiling D ρ p*depth (F.position j-c)^(β/2) ≤ R :=
    mul_le_mul_of_nonneg_left (rpow_le_rpow (depth_pos _).le h₁.2 (half_pos h.rate.1).le)
      (zero_le_one.trans hh.start)
  have hr : 1 ≤ R := (one_le_mul_of_one_le_of_one_le hh.start
    (one_le_rpow (depth_one _) (half_pos h.rate.1).le)).trans he
  have hd := (Chart.drift_bound h.packet h.shape h.limits h.widths h.step h.thin h.drift
    (h.rate.2.trans (by norm_num : (1:ℝ)/100 ≤ 1/2)) h.absorb h₁.1).trans he
  refine ⟨hr,(hh.control j h₁.1).trans (mul_le_mul_of_nonneg_right he hh.size.le),?_⟩
  rw [mark,abs_mul,abs_mul,mul_assoc R]
  exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (h.test.bounded _)).trans (mul_le_mul hd (amplitude_le h.law h.shape h.limits _ _)
      (abs_nonneg _) (zero_le_one.trans hr))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Calibration
end
