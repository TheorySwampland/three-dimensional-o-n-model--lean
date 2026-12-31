module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Corner.Error
import Mathlib.Tactic.Ring

/-! The mixed-difference truncation and the local redraw share
one joint law, which may carry the microscopic tilt. -/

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
variable {d ℓ : ℕ} {E : ℝ}

def AccurateAt (P : Sensor A 0 L) (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ]
    (u t n : ℕ) (E : ℝ) : Prop :=
  ∀ i ∈ box n, (∫ q, |stepRatio P μ t (future R u t i) i q.1 q.1 q.2 - 1| ∂μ) ≤ E

def TruncatesAt (P : Sensor A 0 L) (μ : Measure (Word A R × Ω)) (t n : ℕ) (E : ℝ) : Prop :=
  ∀ i ∈ box n, ∀ T ⊆ box R, (∫ q, Reflect.Trial.loss (increment P (Carrier.extend q.1) T i q.2 -
    increment P (Carrier.extend q.1) (T ∩ StatisticalMechanics.move i (box t)) i q.2) ∂μ) ≤ E

theorem reading_error (h : Reported ν p P κ δ) {E : ℝ} (hE : AccurateAt P μ u t n E)
    (hi : i ∈ box n) :
    (∫ q, Reflect.Trial.loss (Angle.reading P μ u t i q.1 q.2 -
      increment P (Carrier.extend q.1) (future R u t i) i q.2) ∂μ) ≤ 2 * E := by
  obtain ⟨_,hb⟩ := step_error_test h μ t (future R u t i) i
  refine (integral_mono_of_nonneg (.of_forall fun q => loss_nonneg _)
    ((hb.integrable μ).const_mul 2) (.of_forall fun q =>
      score_loss h μ t (future R u t i) i q.1 q.2)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hE i hi) zero_le_two


theorem truncate_bound (hE : TruncatesAt P μ t n E) (hi : i ∈ box n)
    (hd : n+t ≤ d) (hℓ : 2*t ≤ ℓ) (u : ℕ) :
    (∫ q, Reflect.Trial.loss (cornerMass P u t d ℓ i q.1 q.2 -
      increment P (Carrier.extend q.1) (future R u t i ∩ StatisticalMechanics.move i (box t)) i q.2) ∂μ) ≤
      (box d).card * (8 * E) := by
  let V := future R u t i
  let W := StatisticalMechanics.move i (box t)
  let F (B : Finset Site) (q : Word A R × Ω) := increment P (Carrier.extend q.1) B i q.2
  let G (B : Finset Site) (q : Word A R × Ω) := F (B ∩ V) q - F (B ∩ V ∩ W) q
  have he (q : Word A R × Ω) : cornerMass P u t d ℓ i q.1 q.2 - F (V ∩ W) q =
      cornerSum d ℓ (fun B => G B q) := by
    have heq := cornerSum_inter (fun B => F B q) (increment_notMem P _ (notMem_empty i) _)
      (T := V ∩ W) (i := i) (t := t) inter_subset_right
      (inter_subset_right.trans (window_box hi hd)) hℓ
    rw [← heq,cornerMass,cornerSum_difference]
    simp only [G,V,W,F,inter_assoc]
  change (∫ q, Reflect.Trial.loss (cornerMass P u t d ℓ i q.1 q.2 - F (V ∩ W) q) ∂μ) ≤ _
  simp only [he]
  exact cornerSum_loss d ℓ G (fun B => (increment_measurable P R _ i).sub (increment_measurable P R _ i))
    fun B => hE i hi (B ∩ V) (inter_subset_right.trans (future_subset ..))

theorem corner_bound (h : Reported ν p P κ δ) (ha : AccurateAt P μ u t n E)
    (hb : TruncatesAt P μ t n E) (hi : i ∈ box n) (hd : n+t ≤ d) (hℓ : 2*t ≤ ℓ) :
    (∫ q, Reflect.Trial.loss (cornerMass P u t d ℓ i q.1 q.2 - Angle.reading P μ u t i q.1 q.2) ∂μ) ≤
      (8*(box d).card + 3)*E := by
  let V := future R u t i
  let X (q : Word A R × Ω) := cornerMass P u t d ℓ i q.1 q.2
  let Y (q : Word A R × Ω) := Angle.reading P μ u t i q.1 q.2
  let F (B : Finset Site) (q : Word A R × Ω) := increment P (Carrier.extend q.1) B i q.2
  have hm : Measurable X := measurable_from_prod_countable_right (cornerMass_measurable P u t d ℓ i)
  have hn : Measurable Y := measurable_from_prod_countable_right (stepScore_measurable h μ t (future R u t i) i)
  have hf (B : Finset Site) : Measurable (F B) := increment_measurable P R B i
  have hs (a b : Word A R × Ω → ℝ) :
      (∫ q, Reflect.Trial.loss (a q - b q) ∂μ) = ∫ q, Reflect.Trial.loss (b q - a q) ∂μ :=
    integral_congr_ae (.of_forall fun q => congrArg (min (1:ℝ)) (abs_sub_comm (a q) (b q)))
  refine (loss_triangle hm (hf (V ∩ StatisticalMechanics.move i (box t))) hn).trans ?_
  rw [hs (F _) Y]
  refine (add_le_add (truncate_bound hb hi hd hℓ u)
    ((loss_triangle hn (hf V) (hf (V ∩ StatisticalMechanics.move i (box t)))).trans
      (add_le_add (reading_error h ha hi) (hb i hi V (future_subset ..))))).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle
end
