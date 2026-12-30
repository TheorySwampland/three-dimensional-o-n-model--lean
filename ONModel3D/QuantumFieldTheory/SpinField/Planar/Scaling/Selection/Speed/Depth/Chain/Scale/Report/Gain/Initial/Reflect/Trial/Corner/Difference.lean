module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Corner.Flux
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Calibration.Score
import Mathlib.Tactic.Ring

/-! Changing the spins and letters inside the updated region
leaves the discarded terms fixed. The difference of the two sums of
translated readings is exactly the difference of their corner sums. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {L R t u m n r b ℓ d : ℕ} {P : Sensor A 0 L} {κ δ : ℝ} {S T : Finset Site} {i j v : Site}
    {ν : ProbabilityMeasure Ω} {p : Reference.Letters A}
    {μ : Measure (Word A R × Ω)} [IsProbabilityMeasure μ]

private theorem diff_restrict {k : ℕ} (hn : n ≤ k) (F G : Site → ℝ)
    (he : ∀ i ∉ box n, F i = G i) :
    (∑ i ∈ box n, F i) - ∑ i ∈ box n, G i = (∑ i ∈ box k, F i) - ∑ i ∈ box k, G i := by
  rw [← sum_sub_distrib,← sum_sub_distrib]
  exact sum_subset (Critical.Cut.box_subset hn) fun i _ hi => sub_eq_zero.mpr (he i hi)

theorem corner_difference (h : Reported ν p P κ δ) (t : ℕ) (hu : u+(ℓ+1+7) ≤ n)
    (hd : n ≤ d) (hR : d+ℓ ≤ R) {x z : Word A R} {σ τ : Ω}
    (hx : ∀ j ∉ box u, Carrier.extend x j = Carrier.extend z j)
    (hs : ∀ w, index 0 L w ∉ box u → σ w = τ w) :
    (∑ i ∈ box n, rungAt ν P ℓ i x σ) - ∑ i ∈ box n, rungAt ν P ℓ i z τ =
    (∑ i ∈ box n, cornerMass P u t d ℓ i x σ) - ∑ i ∈ box n, cornerMass P u t d ℓ i z τ := by
  have he := diff_restrict hd (fun i => rungAt ν P ℓ i x σ) (fun i => rungAt ν P ℓ i z τ)
    fun i hi => (rungAt_local h ℓ i).outer hi hu hx hs
  have hn : n ≤ R := by omega
  have hf := diff_restrict hn (fun i => cornerMass P u t d ℓ i x σ)
    (fun i => cornerMass P u t d ℓ i z τ) fun i hi =>
      (cornerMass_local P u t d ℓ i).outer hi (by omega) hx hs
  rw [he,hf,cornerMass_sum P u t hR,cornerMass_sum P u t hR]
  simp only [rungAt_eq h,sum_sub_distrib]
  rw [level_sum ν (show u+7 ≤ d by omega) hs,sub_sub_sub_cancel_right]

/-- Local difference between the finite corner contribution and the
logarithmic update score. -/
def discrepancy (ν : ProbabilityMeasure Ω) (p : Reference.Letters A) (P : Sensor A 0 L)
    (u t n ℓ : ℕ) (i : Site) (x : Word A R) (σ : Ω) : ℝ :=
  cornerMass P u t (n+2*ℓ) ℓ i x σ - score ν p P u t i x σ

theorem discrepancy_measurable (h : Reported ν p P κ δ) (u t n ℓ : ℕ) (i : Site) (x : Word A R) :
    Measurable (discrepancy ν p P u t n ℓ i x) :=
  (cornerMass_measurable P u t _ ℓ i x).sub (score_measurable h u t i x)

theorem discrepancy_local (ν : ProbabilityMeasure Ω) (p : Reference.Letters A) (P : Sensor A 0 L)
    (u n : ℕ) (ht : 1 ≤ t) (htℓ : t ≤ ℓ) (i : Site) :
    LocalRead (R := R) L (ℓ+1) i (discrepancy ν p P u t n ℓ i) := by
  intro x z σ τ hx hs
  exact congrArg₂ (· - ·) (cornerMass_local P u t (n+2*ℓ) ℓ i x z σ τ hx hs)
    ((score_local ν p P u ht i).mono (htℓ.trans (Nat.le_succ _)) x z σ τ hx hs)

theorem discrepancy_difference (h : Reported ν p P κ δ) (ht : 1 ≤ t)
    (hu : u+(ℓ+1+7) ≤ n) (hR : n+3*ℓ ≤ R) (hr : r+t ≤ u)
    {x z : Word A R} {σ τ : Ω} (hx : ∀ j ∉ box r, Carrier.extend x j = Carrier.extend z j)
    (hs : ∀ w, index 0 L w ∉ box u → σ w = τ w) :
    (∑ i ∈ box n, rungAt ν P ℓ i x σ) - ∑ i ∈ box n, rungAt ν P ℓ i z τ =
      ((∑ i ∈ box n, discrepancy ν p P u t n ℓ i x σ) -
        ∑ i ∈ box n, discrepancy ν p P u t n ℓ i z τ) +
      ((∑ i ∈ box u, score ν p P u t i x σ) - ∑ i ∈ box u, score ν p P u t i z τ) := by
  have h₁ := corner_difference h t hu (Nat.le_add_right n (2*ℓ)) (by omega)
    (x := x) (z := z) (fun j hj => hx j fun he => hj (Critical.Cut.box_subset (by omega) he)) hs
  have h₂ := diff_restrict (show u ≤ n by omega) (fun i => score ν p P u t i x σ)
    (fun i => score ν p P u t i z τ)
    (fun _ hi => score_exterior ν p P ht (by omega) hr hi hx hs)
  simp only [discrepancy,sum_sub_distrib]
  rw [h₁,h₂]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
