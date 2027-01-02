module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Realization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse.Complete

/-! On the original lattice each prefix remains between zero and one and depends only on the largest of the boxes used so far. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade

open Critical NonGaussian Filter MeasureTheory
open Letter.Packet.Field.Annulus (region beyond)
open Recovery.Strong.Magnetic (info)
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
local notation "Φ" => Field 2
open Stress.Fixed Stress.Fixed.Construction
open Shell (mirror mirror_nonneg)
open Construction.Reverse (Test)
open Real (exp)

variable {ν : ProbabilityMeasure Ω} {P : FieldLaw 2}
    {T C B γ c D H α₀ η : ℝ} {a : Strip T} {p j k l m : ℕ} {X Y : Observable}

theorem Realization.gap (v : Realization ν P a) (hT : 4 ≤ T) (hj : j+1 < a.count) :
    ∀ᶠ k in atTop, 2 * v.scale k j ≤ v.scale k (j+1) := by
  filter_upwards [v.growth j hj] with k hk
  have he := (mul_le_mul_of_nonneg_right hT (Nat.cast_nonneg (v.scale k j))).trans hk
  exact_mod_cast (by linarith only [he] : 2*(v.scale k j:ℝ) ≤ v.scale k (j+1))

theorem Realization.each (v : Realization ν P a) (hj : j < a.count) :
    ∀ᶠ k in atTop, Test (v.scale k j) (v.probe k j) :=
  (v.localize j hj).mono fun _ h => ⟨h.1.1,h.2.1,h.2.2⟩

theorem Realization.whole (v : Realization ν P a) (hT : 4 ≤ T) (hj : j < a.count) :
    ∀ᶠ k in atTop, Test (v.scale k j) (history (v.probe k) j) := by
  induction j with
  | zero => simpa only [history_zero] using v.each hj
  | succ j ih =>
    filter_upwards [ih (Nat.lt_of_succ_lt hj),v.each hj,v.gap hT hj] with k hh hf hg
    have hn : v.scale k j ≤ v.scale k (j+1) := by omega
    rw [history_succ]
    refine ⟨hh.measurable.mul hf.measurable,fun σ τ hστ =>
      congrArg₂ (· * ·) (hh.support.mono (Finset.coe_subset.mpr
        (Critical.Cut.box_subset hn)) hστ) (hf.support hστ),fun σ => ?_⟩
    exact ⟨mul_nonneg (hh.range σ).1 (hf.range σ).1,
      (mul_le_of_le_one_right (hh.range σ).1 (hf.range σ).2).trans (hh.range σ).2⟩

theorem Realization.mean_le (v : Realization ν P a) (hT : 4 ≤ T)
    (hj : j < a.count) (he : Rare P a η) (hη : η < exp (-H)) :
    ∀ᶠ k in atTop, (∫ σ, history (v.probe k) j σ ∂ν.toMeasure) ≤ exp (-H) := by
  have ht := (v.mean j hj).eventually_le_const ((he j hj).trans_lt hη)
  cases j with
  | zero => simpa only [history_zero] using ht
  | succ j =>
    filter_upwards [ht,v.whole hT hj,v.whole hT (Nat.lt_of_succ_lt hj),v.each hj]
      with k hk h₀ h₁ h₂
    refine (integral_mono (h₀.bounded.integrable ν) (h₂.bounded.integrable ν)
      (fun σ => ?_)).trans hk
    rw [history_succ,Pi.mul_apply]
    exact mul_le_of_le_one_left (h₂.range σ).1 (h₁.range σ).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade
end
