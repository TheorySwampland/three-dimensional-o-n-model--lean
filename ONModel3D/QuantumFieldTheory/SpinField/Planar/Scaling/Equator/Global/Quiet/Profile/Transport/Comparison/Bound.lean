module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Comparison.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Plain.Volume
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The ordinary products only need the volume of the central ball. The
restored point difference may instead be summed on the whole outer domain. -/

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

def ballFee (r C : ℝ) := 27*9^3*(4*r)^3*(4*r*C)

theorem ball_sum (hr : 0 < r) (hL : 4*r ≤ R) (hl : 1 ≤ 4*r*exp F.t)
    (hc : 0 ≤ C) (hw : ∀ z, |W₁ z| ≤ 1)
    (hz : ∀ z, 4*r ≤ ‖F.position z‖ → W₁ z = 0)
    (hy : ∀ z, ‖F.position z‖ < 4*r → |V₁ z| ≤ C) (i : Fin 3) :
    |quadrature F R i W₁ V₁| ≤ ballFee r C := by
  refine compact_volume hl (show 0 ≤ 4*r*C by positivity) ?_ ?_ hL
  · intro z
    rcases lt_or_ge ‖F.position z‖ (4*r) with h|h
    · rw [Frame.ringMoment,abs_mul,abs_mul,abs_mul,
        abs_of_pos (by positivity : 0 < ((exp F.t)^3)⁻¹)]
      have hv := (mul_le_of_le_one_left (abs_nonneg (F.position z i)) (hw z)).trans
        (coord h.le i)
      exact (mul_le_mul (mul_le_mul_of_nonneg_right hv (by positivity)) (hy _ h)
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    simp only [Frame.ringMoment,hz z h,zero_mul,abs_zero]
    positivity
  intro z h
  rw [Frame.ringMoment,hz z h,zero_mul,zero_mul,zero_mul]

theorem outer_sum (hr : 0 < r) (hL : 4*r ≤ R) (hl : 1 ≤ 4*r*exp F.t)
    (hc : 0 ≤ C) (hy : ∀ z, ‖F.position z‖ < 4*r → |V₁ z| ≤ C) (i : Fin 3) :
    |quadrature F R i (outer F r) V₁| ≤ ballFee r C :=
  ball_sum (W₁ := Ward.outer F r) hr hL hl hc (fun z => by
    rw [outer,abs_of_nonneg (cut_mem _ _).1]; exact (cut_mem ..).2)
    (fun _ h => cut_zero hr h) hy i

theorem band_sum (hr : 0 < r) (hL : 4*r ≤ R) (hl : 1 ≤ 4*r*exp F.t)
    (hc : 0 ≤ C) (hy : ∀ z, ‖F.position z‖ < 4*r → |V₁ z| ≤ C) (i : Fin 3) (b : ℝ) :
    |quadrature F R i (bandGate F r b) V₁| ≤ ballFee r C :=
  ball_sum hr hL hl hc (band_bound F b r)
    (fun z h => by rw [bandGate,outer,cut_zero hr h,zero_mul]) hy i

def farFee (R C : ℝ) := 27*9^3*R^3*(4*R*C)

theorem far_sum (hr : 0 < r) (hR : 0 < R) (hl : 1 ≤ R*exp F.t)
    (hc : 0 ≤ C) (hy : ∀ z, r < ‖F.position z‖ → |V₁ z| ≤ C) (i : Fin 3) :
    |quadrature F R i (bandGate F R r) V₁| ≤ farFee R C := by
  have hb (z : Site) :
      |F.ringMoment (bandGate F R r) i z * V₁ z| ≤ ((exp F.t)^3)⁻¹*(4*R*C) := by
    by_cases hz : bandGate F R r z = 0
    · rw [Frame.ringMoment,hz,zero_mul,zero_mul,zero_mul,abs_zero]
      positivity
    obtain ⟨h₁,h₂⟩ := band_support hr hR hz
    rw [Frame.ringMoment,abs_mul,abs_mul,abs_mul,abs_of_pos (by positivity : 0 < ((exp F.t)^3)⁻¹)]
    have hv := (mul_le_of_le_one_left (abs_nonneg (F.position z i)) (band_bound F r R z)).trans
      (coord h₂.le i)
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hv (by positivity)) (hy _ h₁)
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun z _ => hb z).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (Frame.extent_volume hl) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
