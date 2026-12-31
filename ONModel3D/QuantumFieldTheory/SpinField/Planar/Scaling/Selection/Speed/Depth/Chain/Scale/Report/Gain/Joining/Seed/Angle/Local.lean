module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle.Score
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Corner.Difference
import Mathlib.Tactic.Ring

/-! Weighted scores are local even with a history-dependent exterior tilt. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {L R t u m n : ℕ} {P : Sensor A 0 L} {κ δ : ℝ} {S T : Finset Site} {i j v : Site}
    {ν : ProbabilityMeasure Ω} {p : Reference.Letters A}
    {μ : Measure (Word A R × Ω)} [IsProbabilityMeasure μ]

open Reflect.Trial

theorem weighted_congr (P : Sensor A 0 L) (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ]
    (ht : 1 ≤ t) {x z : Word A R} {σ τ : Ω}
    (hx : ∀ j ∈ StatisticalMechanics.move i (box t), Carrier.extend x j = Carrier.extend z j)
    (hs : ∀ w, index 0 L w ∈ StatisticalMechanics.move i (box t) → index 0 L w ∉ (future R u t i).erase i → σ w = τ w) :
    Angle.reading P μ u t i x σ = Angle.reading P μ u t i z τ := by
  have hi : i ∈ StatisticalMechanics.move i (box t) := in_window.mpr fun _ => by simp
  have ha := siteLog_congr (T := future R u t i) P (hx i hi) fun w hw hnear =>
    hs w (in_window.mpr fun a => (hnear a).trans (by exact_mod_cast ht)) hw
  have hk : key L t (future R u t i) i (x,σ) = key L t (future R u t i) i (z,τ) :=
    key_eq hx fun w hw => hs w (mem_sdiff.mp hw).1 fun he =>
      (mem_sdiff.mp hw).2 (mem_erase.mp he).2
  have hb := localDensity_congr P μ hk fun w hw => hs w
    (hw.symm ▸ hi) fun he => (mem_erase.mp he).1 hw
  rw [Angle.reading,Angle.reading,stepScore,stepScore,ha,hb]

theorem weighted_local (P : Sensor A 0 L) (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ]
    (u : ℕ) (ht : 1 ≤ t) (i : Site) :
    LocalRead (R := R) L t i (Angle.reading P μ u t i) :=
  fun _ _ _ _ hx hs => weighted_congr P μ ht hx fun w hw _ => hs w hw

theorem weighted_exterior (P : Sensor A 0 L) (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ]
    (ht : 1 ≤ t) (hu : u ≤ R) {r : ℕ} (hr : r + t ≤ u) (hi : i ∉ box u)
    {x z : Word A R} {σ τ : Ω} (hx : ∀ j ∉ box r, Carrier.extend x j = Carrier.extend z j)
    (hs : ∀ w, index 0 L w ∉ box u → σ w = τ w) :
    Angle.reading P μ u t i x σ = Angle.reading P μ u t i z τ := by
  refine weighted_congr P μ ht (fun j hj => hx j fun hj' => hi ?_) fun w _ hw =>
    hs w fun he => hw (mem_future_erase.mpr ⟨Critical.Cut.box_subset hu he,rank_before t he hi⟩)
  have ha : i ∈ StatisticalMechanics.move j (box t) := in_window.mpr fun a => by
    rw [abs_sub_comm]
    exact in_window.mp hj a
  exact Critical.Cut.box_subset hr (translated_box_mem hj' ha)

variable {ℓ : ℕ}

/-- The difference between the corner truncation and the local score. -/
def residual (P : Sensor A 0 L) (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ]
    (u t n ℓ : ℕ) (i : Site) (x : Word A R) (σ : Ω) :=
  cornerMass P u t (n+2*ℓ) ℓ i x σ - Angle.reading P μ u t i x σ

theorem residual_measurable (h : Reported ν p P κ δ)
    (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ] (u t n ℓ : ℕ) (i : Site) (x : Word A R) :
    Measurable (residual P μ u t n ℓ i x) :=
  (cornerMass_measurable P u t _ ℓ i x).sub (stepScore_measurable h μ _ _ _ x)

theorem residual_local (P : Sensor A 0 L) (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ]
    (u n : ℕ) (ht : 1 ≤ t) (htℓ : t ≤ ℓ) (i : Site) :
    LocalRead (R := R) L (ℓ+1) i (residual P μ u t n ℓ i) := by
  intro x z σ τ hx hs
  exact congrArg₂ (· - ·) (cornerMass_local P u t (n+2*ℓ) ℓ i x z σ τ hx hs)
    ((weighted_local P μ u ht i).mono (htℓ.trans (Nat.le_succ _)) x z σ τ hx hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle
end
