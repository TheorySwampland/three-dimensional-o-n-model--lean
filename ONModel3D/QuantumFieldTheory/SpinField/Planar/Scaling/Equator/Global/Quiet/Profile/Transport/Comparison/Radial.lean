module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Comparison.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The uncontracted point pairing has an integrable first moment even
without the signed cancellation used for the pure scalar pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics Real Set
open Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Insertion (Frame PositiveSource CompactSource cut cut_mem cut_one cut_zero)
open Rigid.Special.Source.Insertion (bulk cov)
open scoped Topology

variable {F : Frame} {a : Velocity} {x y o : Point 2} {i : Fin 3}
    {f ω : Point 2 → ℝ} {B L D u v r M K H : ℝ}

open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.LatticeMaximalCorrelation (shift_sub)
open Selection.Observation.Estimate.Discrete (Raw)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Rigid.Special.Source.Insertion (point_bounded)

variable {ν : State} {g : Gauge F.ν B} {c : Costs F.ν}
    {U : Raw} {z : Site} {d b e A : ℝ} {X Y : Observable}

open Rigid.Special.Source.Insertion (mean_smul mean_sub mean_add Density)
open Rigid.Special.Source.Lattice (siteAt site_measurable cell_change)
variable {Z : Observable} {ι : Type} {S T : Point 2 → Observable}

open Selection.Speed (spacing)
open Construction.Displacement (step)
open QFTInfra.LatticeMaximalCorrelation renaming shift → translateMark

variable {I : Finset Site} {j : Fin 3} {w : Site} {χ : Site → ℝ}

open Insertion (cut_scale cut_smooth cut_compact Edge)
variable {p q v₀ : Point 2} {C J : ℝ}

open Insertion (Pricing Rate expense)
open Equator.Quiet.Profile.Price (Exponential Hole)
variable {P : Pricing F.ν B} {q₀ : Hole} {G : Point 2 → ℝ}

open Rigid.Special.Source.Flux (Stage)
open QFTInfra.LatticeMaximalCorrelation (shift_zero)
variable {κ : Primitive.Control} {W : ℝ → FieldLaw 2} {O : Set (FieldLaw 2)}
    {T N R q p L₀ C₀ J₀ Z₀ A₀ D₀ H₀ : ℝ} {m n k : ℕ}

variable {E : Engine F B} {y₀ : ℝ}
    {W₁ W₂ V₁ V₂ : Site → ℝ}

def radialFee (r C : ℝ) := Count.volumeCost*(2*C) * Insertion.dyadicCost (1/8) * (4*r)^(1/8:ℝ)

theorem radial_layer (h : F.Radial r W₁) (hr : 0 < r) (hl : 128 ≤ r*exp F.t) (hc : 0 ≤ C)
    (hy : ∀ z, ‖F.position z‖ ∈ Icc r (2*r) → |V₁ z| ≤ C*r^(-(31/8:ℝ))) (i : Fin 3) :
    |∑ z ∈ Count.annulus (Count.inner (exp F.t) r), F.ringMoment W₁ i z * V₁ z| ≤
      Count.volumeCost*(2*C)*r^(1/8:ℝ) := by
  have hb (z : Site) : |F.ringMoment W₁ i z * V₁ z| ≤
      ((exp F.t)^3)⁻¹*(2*C*(r*r^(-(31/8:ℝ)))) := by
    by_cases hz : W₁ z = 0
    · rw [Frame.ringMoment,hz,zero_mul,zero_mul,zero_mul,abs_zero]
      positivity
    rw [abs_mul]
    exact (mul_le_mul (h.moment_le hr i z) (hy z (h.support z hz)) (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun z _ => hb z).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (Count.annulus_volume (exp_pos _) hl) (by positivity :
    0 ≤ 2*C*(r*r^(-(31/8:ℝ))))).trans_eq ?_
  have he : r^4*r^(-(31/8:ℝ)) = r^(1/8:ℝ) := by
    rw [← rpow_natCast r 4,← rpow_add hr]
    norm_num
  calc
    _ = Count.volumeCost*(2*C)*(r^4*r^(-(31/8:ℝ))) := by ring
    _ = _ := by rw [he]

theorem radial_sum (hb : 0 < b) (hr : 0 < r) (hd : b ≤ 4*r)
    (hR : r ≤ R) (hl : 128 ≤ b*exp F.t) (hc : 0 ≤ C)
    (hy : ∀ s ∈ Icc b (4*r), ∀ z, ‖F.position z‖ ∈ Icc s (2*s) →
      |V₁ z| ≤ C*s^(-(31/8:ℝ))) (i : Fin 3) :
    |quadrature F R i (bandGate F r b) V₁| ≤ radialFee r C := by
  have hp := Count.volumeCost_pos
  exact (F.radial_cut hb hr hR).series hb hd hl
    (by positivity : 0 ≤ Count.volumeCost*(2*C)) (by norm_num : (0:ℝ) < 1/8) i
    (fun s hs _ h => radial_layer h (hb.trans_le hs.1) (hl.trans
      (mul_le_mul_of_nonneg_right hs.1 (exp_pos F.t).le)) hc (hy s hs) i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
