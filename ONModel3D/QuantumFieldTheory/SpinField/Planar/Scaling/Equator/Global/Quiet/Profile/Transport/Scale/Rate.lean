module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Comparison.Radial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Paid.Full
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common one-insertion price at every separation. Keep the optical
correction independent of the observation radius and pay the small Hölder
loss at the local wall. -/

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

open Frame (Shell)
variable {Λ : Shell F.ν B κ} {σ ξ t s δ μ l α G₀ : ℝ}

def uniformFee (Λ : Shell ν B κ) (H₀ : ℝ) := ∀ Y ≥ (1:ℝ), ∀ H, |H| ≤ Y →
  |Insertion.Short.fee Λ.P Λ.T κ.cost Λ.K H Λ.σ| ≤ H₀*Y

theorem uniform_fee (Λ : Shell ν B κ) : ∃ H₀ > (0:ℝ), uniformFee Λ H₀ := by
  obtain ⟨K,hK,he⟩ := Frame.fee_growth Λ.P Λ.T κ.cost Λ.K Λ.σ
  exact ⟨K,hK,fun Y hy H hh => by
    simpa only [pow_one] using he Y hy H H hh hh⟩

def priceFactor (Λ : Shell ν B κ) (H₀ : ℝ) :=
  ((|Insertion.Short.scalar Λ.P Λ.T κ.cost|+H₀)*(H₀+1) + B*Λ.P.magnetic) *
    Shell.δ^(-(49/16:ℝ))

theorem factor_pos (Λ : Shell ν B κ) (hB : 0 ≤ B) (hH : 0 < H₀) :
    0 < priceFactor Λ H₀ := by
  have hm := Λ.P.magnetic_pos
  have hd : 0 < Shell.δ := by unfold Shell.δ; norm_num
  unfold priceFactor
  positivity

theorem radius_cost (Λ : Shell ν B κ) (hB : 0 ≤ B) (hH : 0 < H₀) (hf : uniformFee Λ H₀)
    (hd : d ∈ Ioc (0:ℝ) 1) (hy : 1 ≤ J) (hx : 0 ≤ t)
    (ha : α ∈ Icc (0:ℝ) H₀) (hq : q ≤ 1/32)
    (hh : |H| ≤ J*d^(-(1/32:ℝ))) (hc : |C| ≤ J) :
    Insertion.Short.cost Λ.P Λ.T κ.cost Λ.K H Λ.σ α q t d C ≤
      ((|Insertion.Short.scalar Λ.P Λ.T κ.cost|+H₀)*(H₀+1)+B*Λ.P.magnetic)*J*d^(-(49/16:ℝ)) := by
  have hp := hd.1
  have hj := zero_lt_one.trans_le hy
  have h₁ : 1 ≤ J*d^(-(1/32:ℝ)) := one_le_mul_of_one_le_of_one_le hy
    (one_le_rpow_of_pos_of_le_one_of_nonpos hp hd.2 (by norm_num))
  have h₂ : α*d^(-(3+q)) + exp (-(t/8)) ≤ (H₀+1)*d^(-(3+1/32:ℝ)) := by
    rw [add_mul,one_mul]
    exact add_le_add (mul_le_mul ha.2
      (rpow_le_rpow_of_exponent_ge hp hd.2 (by linarith only [hq])) (by positivity) hH.le)
      ((exp_le_one_iff.mpr (by linarith only [hx])).trans
        (one_le_rpow_of_pos_of_le_one_of_nonpos hp hd.2 (by norm_num)))
  let S := Insertion.Short.scalar Λ.P Λ.T κ.cost
  have h₃ := add_le_add ((le_abs_self S).trans
    (le_mul_of_one_le_right (abs_nonneg S) h₁))
    ((le_abs_self _).trans (hf _ h₁ H hh))
  have hm := Λ.P.magnetic_pos
  have hn := ha.1
  have h₄ := mul_le_mul h₃ h₂ (by positivity) (by positivity)
  have h₅ := mul_le_mul (mul_le_mul_of_nonneg_left hc (mul_nonneg hB hm.le))
    (rpow_le_rpow_of_exponent_ge hp hd.2 (by norm_num : -(49/16:ℝ) ≤ -(3/4:ℝ)))
    (by positivity) (by positivity)
  refine (add_le_add h₄ h₅).trans_eq ?_
  have he : d^(-(49/16:ℝ)) = d^(-(1/32:ℝ))*d^(-(3+1/32:ℝ)) := by
    rw [← rpow_add hp]; norm_num
  rw [he]
  unfold S
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
