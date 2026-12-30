module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Corner.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Corner.Increment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Calibration.Score
import Mathlib.Tactic.Ring

/-! The full corner contribution and the local logarithmic score
agree up to a small error on the true sample. First truncate every
rectangle to the same window, then collapse all corners at once. -/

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

variable {d ℓ : ℕ} {E : ℝ}

theorem cornerMass_truncate (hE : Truncates ν p P t n R E) (hi : i ∈ box n)
    (hd : n+t ≤ d) (hℓ : 2*t ≤ ℓ) (u : ℕ) :
    (∫ q, loss (cornerMass P u t d ℓ i q.1 q.2 -
      increment P (Carrier.extend q.1) (future R u t i ∩ move i (box t)) i q.2) ∂samples ν p P R) ≤
      (box d).card * (8 * E) := by
  let V := future R u t i
  let W := move i (box t)
  let F (B : Finset Site) (q : Word A R × Ω) := increment P (Carrier.extend q.1) B i q.2
  let G (B : Finset Site) (q : Word A R × Ω) := F (B ∩ V) q - F (B ∩ V ∩ W) q
  have he (q : Word A R × Ω) : cornerMass P u t d ℓ i q.1 q.2 - F (V ∩ W) q =
      cornerSum d ℓ (fun B => G B q) := by
    have heq := cornerSum_inter (fun B => F B q) (increment_notMem P _ (notMem_empty i) _)
      (T := V ∩ W) (i := i) (t := t) inter_subset_right
      (inter_subset_right.trans (window_box hi hd)) hℓ
    rw [← heq,cornerMass,cornerSum_difference]
    simp only [G,V,W,F,inter_assoc]
  change (∫ q, loss (cornerMass P u t d ℓ i q.1 q.2 - F (V ∩ W) q) ∂samples ν p P R) ≤ _
  simp only [he]
  exact cornerSum_loss d ℓ G (fun B => (increment_measurable P R _ i).sub (increment_measurable P R _ i))
    fun B => hE i hi (B ∩ V) (inter_subset_right.trans (future_subset ..))

theorem cornerMass_loss (h : Reported ν p P κ δ) (ha : Accurate ν p P u t n R E)
    (hb : Truncates ν p P t n R E) (hi : i ∈ box n) (hd : n+t ≤ d) (hℓ : 2*t ≤ ℓ) :
    (∫ q, loss (cornerMass P u t d ℓ i q.1 q.2 - score ν p P u t i q.1 q.2) ∂samples ν p P R) ≤
      (8*(box d).card + 3)*E := by
  let μ := samples ν p P R
  let V := future R u t i
  let X (q : Word A R × Ω) := cornerMass P u t d ℓ i q.1 q.2
  let Y (q : Word A R × Ω) := score ν p P u t i q.1 q.2
  let F (B : Finset Site) (q : Word A R × Ω) := increment P (Carrier.extend q.1) B i q.2
  have hm : Measurable X := measurable_from_prod_countable_right (cornerMass_measurable P u t d ℓ i)
  have hn : Measurable Y := measurable_from_prod_countable_right (score_measurable h u t i)
  have hf (B : Finset Site) : Measurable (F B) := increment_measurable P R B i
  have hs (a b : Word A R × Ω → ℝ) :
      (∫ q, loss (a q - b q) ∂μ) = ∫ q, loss (b q - a q) ∂μ :=
    integral_congr_ae (.of_forall fun q => congrArg (min (1:ℝ)) (abs_sub_comm (a q) (b q)))
  refine (loss_triangle hm (hf (V ∩ move i (box t))) hn).trans ?_
  rw [hs (F _) Y]
  refine (add_le_add (cornerMass_truncate hb hi hd hℓ u)
    ((loss_triangle hn (hf V) (hf (V ∩ move i (box t)))).trans
      (add_le_add (score_error h ha hi) (hb i hi V (future_subset ..))))).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
