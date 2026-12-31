module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Outer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The large record for the energy need not be the deletion region.
Only the number of deleted weights enters the constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap

open MeasureTheory StatisticalMechanics NonGaussian Filter Carrier Reference
open UniqueCFT.Report (Law)
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (combine)
open Joining.Experiment (Family)
local notation "Ω" => SpinConfiguration 2
open scoped Classical ENNReal ProbabilityTheory
variable {ι A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure Ω} {m : ℕ} {κ : ℝ} {f : Family ι A ν m}
    {l : Filter ι}
open Model
open Real (exp)

variable [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route A (Word A m)} {J : Word A m → Law U} {b : U → A}
    {G : Balance.Book (Word A m) U} (y : Model f κ) (t : Balance.Track A ρ J b G)
    {j : ι} {v : Site} {R : ℕ}

open Stress.Fixed.Construction.Mesh.Root
variable {H d C D M : ℝ} {B : ℕ → ℝ} {k start j' : ℕ}

open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Construction.Mesh.Root.Block (region)
variable {p Z : ℝ} {r : ℕ}

theorem bound (h : Extract.Plane (f.rows j) (y.P j) v r)
    (g : Extract.Plane (f.rows j) (y.P j) v R) (hp : 0 < p)
    (hz : 0 < Z) (hZ : Z/2 ≤ normalizer f t j) {X : Ω → ℝ} (hx : IsBoundedObservable X) :
    (∫ q, X q.2 ∂(y.field t g).joint.toMeasure) ≤
      (((3/2:ℝ)^(box r).card * 2)*p/Z) * ∫ σ, outer y j p v r σ * |X σ| ∂ν.toMeasure := by
  refine (strip (y.field t g) (y.field t h) rfl
    (fun i _ z => (Extract.exp_bound (f.prices j) (v+i) z).2) hx).trans ?_
  have hn := (half_pos hz).trans_le hZ
  change (3/2:ℝ)^(box r).card * (∫ σ, (y.field t h).G σ * |X σ| ∂ν.toMeasure) ≤ _
  simp_rw [scaled y t h hp hn,mul_assoc (p / normalizer f t j)]
  rw [integral_const_mul,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun σ =>
    mul_nonneg (outer_pos y h hp σ).le (abs_nonneg _))
  have hd : (p / normalizer f t j) ≤ 2*p/Z := by
    refine (div_le_div_of_nonneg_left hp.le (half_pos hz) hZ).trans_eq ?_
    field_simp
  refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq ?_
  ring

omit [Nonempty A] in
theorem unit (h : Extract.Plane (f.rows j) (y.P j) v r) (hp : 0 < p)
    (hl : (3/2:ℝ)^((f.layout j).leaf.card) ≤ p) (σ : Ω) :
    outer y j p v r σ ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨(outer_pos y h hp σ).le,?_⟩
  rw [outer,dite_eq_left h.room,Extract.outer]
  let a := Extract.cell (f.rows j) (Extract.reverse m (y.L j) v σ)
  refine (div_le_one hp).mpr (le_trans (Finset.prod_le_prod₀ (fun z _ =>
    (a z).mean_nonneg fun b => (Extract.factor_pos (f.prices j) z b).le)
    (fun z _ => (a z).mean_le fun b => ((f.prices j).bounds z b).2)) ?_)
  rw [Finset.prod_const]
  refine (pow_le_pow_right₀ (by norm_num : 1 ≤ (3/2:ℝ)) ?_).trans hl
  simpa only [Fintype.card_coe] using
    Finset.card_le_univ (Seed.Extract.outside (Extract.place h.room))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end
