module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Calibration.Identity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Calibration.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Draw.Cost

/-! Each score sees only nearby letters and earlier spins.
Outside the updated box it takes the same value at both ends of a
matched trial. -/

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
    {L R t u m n : ℕ} {P : Sensor A 0 L} {κ δ : ℝ} {S T : Finset Site} {i j v : Site}
    {ν : ProbabilityMeasure Ω} {p : Reference.Letters A}
    {μ : Measure (Word A R × Ω)} [IsProbabilityMeasure μ]

theorem score_measurable (h : Reported ν p P κ δ) (u t : ℕ) (i : Site) (x : Word A R) :
    Measurable (score ν p P u t i x) :=
  stepScore_measurable h _ _ _ _ x

theorem contrast_measurable (h : Reported ν p P κ δ) (u t : ℕ) (x z : Word A R) :
    Measurable (contrast ν p P u t x z) :=
  (Finset.measurable_fun_sum _ fun i _ => score_measurable h u t i x).sub
    (measurable_load P _ _)

theorem score_congr (ν : ProbabilityMeasure Ω) (p : Reference.Letters A) (P : Sensor A 0 L)
    (ht : 1 ≤ t) {x z : Word A R} {σ τ : Ω}
    (hx : ∀ j ∈ move i (box t), Carrier.extend x j = Carrier.extend z j)
    (hs : ∀ w, index 0 L w ∈ move i (box t) → index 0 L w ∉ (future R u t i).erase i → σ w = τ w) :
    score ν p P u t i x σ = score ν p P u t i z τ := by
  have hi : i ∈ move i (box t) := in_window.mpr fun _ => by simp
  have ha := siteLog_congr (T := future R u t i) P (hx i hi) fun w hw hnear =>
    hs w (in_window.mpr fun a => (hnear a).trans (by exact_mod_cast ht)) hw
  have hk : key L t (future R u t i) i (x,σ) = key L t (future R u t i) i (z,τ) :=
    key_eq hx fun w hw => hs w (mem_sdiff.mp hw).1 fun he =>
      (mem_sdiff.mp hw).2 (mem_erase.mp he).2
  have hb := localDensity_congr P (samples ν p P R) hk fun w hw => hs w
    (hw.symm ▸ hi) fun he => (mem_erase.mp he).1 hw
  rw [score,score,stepScore,stepScore,ha,hb]

theorem score_local (ν : ProbabilityMeasure Ω) (p : Reference.Letters A) (P : Sensor A 0 L)
    (u : ℕ) (ht : 1 ≤ t) (i : Site) :
    LocalRead (R := R) L t i (score ν p P u t i) :=
  fun _ _ _ _ hx hs => score_congr ν p P ht hx fun w hw _ => hs w hw

theorem score_exterior (ν : ProbabilityMeasure Ω) (p : Reference.Letters A) (P : Sensor A 0 L)
    (ht : 1 ≤ t) (hu : u ≤ R) {r : ℕ} (hr : r + t ≤ u) (hi : i ∉ box u)
    {x z : Word A R} {σ τ : Ω} (hx : ∀ j ∉ box r, Carrier.extend x j = Carrier.extend z j)
    (hs : ∀ w, index 0 L w ∉ box u → σ w = τ w) :
    score ν p P u t i x σ = score ν p P u t i z τ := by
  refine score_congr ν p P ht (fun j hj => hx j fun hj' => hi ?_) fun w _ hw =>
    hs w fun he => hw (mem_future_erase.mpr ⟨Critical.Cut.box_subset hu he,rank_before t he hi⟩)
  have ha : i ∈ move j (box t) := in_window.mpr fun a => by
    rw [abs_sub_comm]
    exact in_window.mp hj a
  exact Critical.Cut.box_subset hr (translated_box_mem hj' ha)

theorem score_error (h : Reported ν p P κ δ) {E : ℝ} (hE : Accurate ν p P u t n R E)
    (hi : i ∈ box n) :
    (∫ q, loss (score ν p P u t i q.1 q.2 -
      increment P (Carrier.extend q.1) (future R u t i) i q.2) ∂samples ν p P R) ≤ 2 * E := by
  let μ := samples ν p P R
  obtain ⟨_,hb⟩ := step_error_test h μ t (future R u t i) i
  refine (integral_mono_of_nonneg (.of_forall fun q => loss_nonneg _)
    ((hb.integrable μ).const_mul 2) (.of_forall fun q =>
      score_loss h μ t (future R u t i) i q.1 q.2)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hE i hi) zero_le_two

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
