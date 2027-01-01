module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Exterior.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Correction.Price
import Mathlib.Tactic.Positivity

/-! Lift the scalar estimate coefficient by coefficient. The locality hypothesis only needs the requested finite order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Exterior

open Finset MeasureTheory StatisticalMechanics NonGaussian Reference
open Chain.Scale.Report.Gain Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Recovery.Layer.Band (domain)
open Recovery.Letter (Sensor Word)
open Meet.Taylor (table)
open UniqueCFT.Report (Law)
open Ladder (Level)
open Real (exp)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] {m n N L k : ℕ} {D U : Finset Site}
    {P : Sensor A 0 L} {ν : ProbabilityMeasure Ω}
    {δ ε κ c C M B ρ : ℝ}
open PowerSeries WordJet WordJet.Refine
open Marginal.Correction (stack reciprocal inverse)
variable [MeasurableSpace A] [MeasurableSingletonClass A] {q : Letters A}
variable {r d : ℕ} {f W : Word A n → Direction}

def Local (k : ℕ) (f : Word A n → Direction) :=
  ∀ i ≤ k, ReadsOn (fun j : ↥(box n) => j.val ∈ box (n/2)) (fun x => coeff i (f x))

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem Local.mul (hf : Local k f) (hw : Local k W) : Local k (fun x => f x * W x) := by
  intro i hi x y e
  change coeff i (f x * W x) = coeff i (f y * W y)
  rw [coeff_mul,coeff_mul]
  refine sum_congr rfl fun j hj => ?_
  have h := mem_antidiagonal.mp hj
  exact congrArg₂ (· * ·) (hf j.1 (by omega) x y e) (hw j.2 (by omega) x y e)

theorem project_coeff {X I : Type} [Fintype X] (p : Law X) (u : X → I)
    (F : X → Direction) (x : X) (i : ℕ) :
    coeff i (project univ p.mass u F x) = expect p u (fun y => coeff i (F y)) x := by
  rw [expect_eq,project,WordJet.Refine.mean,coeff_C_mul,map_sum]
  simp only [coeff_C_mul,Balance.weight,Meet.Prefix.collect,div_eq_inv_mul]

def total (k : ℕ) (C : ℝ) := (k+1:ℝ)*(4*charge C)

theorem project_change (hs : Ring ν δ c C) (hC : 0 ≤ C)
    (h : Reported ν q P κ ε) (hε : ε ≤ δ) (hD : D ⊆ box (n/4)) (hn : 32 ≤ n)
    (hU : box n ⊆ U) (hr : 0 < r) (hM : 1 ≤ M)
    (hf : BoundedJet (table q h.entries_pos (box n)) k (2*r) M f)
    (hF : Local k f) :
    BoundedJet (table q h.entries_pos U) k r (total k C*M^2*exp (-(c/r/2*n)))
      (fun x =>
        project univ (table q h.entries_pos U).mass (read D) (f ∘ Meet.Reading.project hU) x -
        project univ (table q h.entries_pos (box n)).mass (read D) f (Meet.Reading.project hU x)) := by
  unfold total
  rw [mul_assoc ((k:ℝ)+1),mul_assoc ((k:ℝ)+1)]
  have := charge_pos hC
  refine stack hr (by positivity) ?_
  intro i hi
  have hq : Moment (table q h.entries_pos (box n)) (2*r) M (fun x => coeff i (f x)) := by
    refine Moment.dom hf fun x => le_trans ?_ (le_abs_self _)
    simpa only [testNorm,realNorm_eq,abs_one,one_pow,mul_one] using
      coeff_le_radius realNorm k 1 hi (f x)
  simp only [map_sub,project_coeff]
  exact real_change hs hC h hε hD hn hU hr hM _ hq (hF i hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Exterior
end
