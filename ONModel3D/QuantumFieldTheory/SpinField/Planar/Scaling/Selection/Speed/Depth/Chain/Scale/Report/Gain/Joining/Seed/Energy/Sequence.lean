module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Prediction.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Vector
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.Positivity

/-! Telescope the actual readings in the sample norm. The marginal
used to prove a single increment may depend on that increment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy

open MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed.Construction.Mesh.Root
open Block (region index tile)
open Stress.Fixed (IsBoundedObservable)
open Recovery.Letter (Sensor Word)
local notation "Ω" => SpinConfiguration 2
open scoped Classical ENNReal ProbabilityTheory
open Filter
open Real (exp)
open Finset
variable {A ι : Type} [Fintype A] {Y : ι → Type} [∀ i, MeasurableSpace (Y i)]
    {l : Filter ι} {e : ∀ i, Experiment A (Y i)}
    {k : ℕ} {D d H C a : ℝ}

def Steps (l : Filter ι) (e : ∀ i, Experiment A (Y i)) (k : ℕ) (a D : ℝ) :=
  ∀ v r, ∀ᶠ i in l, lpNorm ((e i).energy v (r+1) - (e i).energy v r) k (e i).μ.toMeasure ≤
    D * exp (-(a*r))

theorem finite_energy {X : Type} [MeasurableSpace X] (e : Experiment A X) (v : Site) (r k : ℕ) :
    MemLp (e.energy v r) k e.μ.toMeasure := by
  obtain ⟨B,hm,hB⟩ := e.bounded v r
  exact MemLp.of_bound hm.aestronglyMeasurable B (.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact hB x)

theorem Steps.bounded (h : Steps l e k a D) (hk : 1 ≤ k) (ha : 0 < a) (hD : 0 ≤ D)
    (v : Site) (r : ℕ) :
    ∀ᶠ i in l, (∫ x, |(e i).energy v r x|^k ∂(e i).μ.toMeasure) ≤
      (D*(1-exp (-a))⁻¹)^k := by
  have hb : ∀ᶠ i in l, lpNorm ((e i).energy v r) k (e i).μ.toMeasure ≤
      ∑ n ∈ range r, D*exp (-a)^n := by
    induction r with
    | zero =>
      exact .of_forall fun i => by
        rw [show (e i).energy v 0 = fun _ => 0 from funext ((e i).zero v)]
        simp
    | succ r ih =>
      filter_upwards [ih,h v r] with i hi hs
      rw [sum_range_succ,← Real.exp_natCast_mul,mul_neg,mul_comm (r:ℝ)]
      exact (lpNorm_le_lpNorm_add_lpNorm_sub' (finite_energy (e i) v r k)
        (by exact_mod_cast hk)).trans (add_le_add hi hs)
  have hr := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)
  have hs : Summable fun r : ℕ => D*exp (-a)^r :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left D
  filter_upwards [hb] with i hi
  rw [← lpNorm_power (finite_energy (e i) v r k).aestronglyMeasurable hk]
  refine pow_le_pow_left₀ lpNorm_nonneg (hi.trans ?_) _
  refine (hs.sum_le_tsum (range r) (fun _ _ => by positivity)).trans_eq ?_
  rw [tsum_mul_left,tsum_geometric_of_lt_one (Real.exp_pos _).le hr]

theorem mean_change {X : Type} [MeasurableSpace X] (e : Experiment A X) (v : Site) (r : ℕ)
    (hk : 1 ≤ k) :
    (∫ x, |e.energy v (r+1) x - e.energy v r x| ∂e.μ.toMeasure) ≤
      lpNorm (e.energy v (r+1) - e.energy v r) k e.μ.toMeasure := by
  have hm := (finite_energy e v (r+1) k).sub (finite_energy e v r k)
  have hl := ENNReal.toReal_mono hm.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le (show 1 ≤ (k:ℝ≥0∞) by exact_mod_cast hk))
  rw [toReal_eLpNorm,toReal_eLpNorm,lpNorm_one_eq_integral_norm hm.aestronglyMeasurable] at hl
  simpa only [Pi.sub_apply,Real.norm_eq_abs] using hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy
end
