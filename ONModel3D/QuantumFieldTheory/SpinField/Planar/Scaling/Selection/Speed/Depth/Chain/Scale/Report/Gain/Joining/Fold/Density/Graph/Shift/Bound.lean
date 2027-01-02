module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Period.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Clock.Motion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The cost of undoing the ordinary discount is charged once to the whole word. The time loss can be chosen arbitrarily small before taking its homogeneous coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift

open Filter Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move Secant
open Network.Flow (Frame Wide)
open scoped Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5400


variable {κ : Type} {F : Frame κ} (o : F.Tables) (u : Wide) {ρ : ℝ}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X}
    {p : Family ℕ X (Table.Map F.Tone)}

open Meet.Resolvent (Sequence)
open Meet.Weight (threshold)
open PowerSeries
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {J : ℕ → ℝ} {d : ℕ → X}

open Real (exp log)
variable {δ : ℝ}

theorem fee_inverse (hδ : Time.Margin F δ) (a : ℤ) (z : Flow.Family) :
    (fee F u (Time.discount F δ) (a,z))⁻¹ ≤
      Flow.load F.ratio.val F.cost u.val z *
        exp (δ * (Time.height F z + (1+|(a:ℝ)|)*log F.period)) := by
  rw [fee,inv_div,div_eq_mul_inv,Time.phase_cost]
  apply mul_le_mul_of_nonneg_left _ (Flow.load_pos F.ratio.property F.cost_pos _ _).le
  refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hδ.pos.le)
  simpa only [Nat.cast_natAbs,Int.cast_abs] using stamp_bound F a z

theorem signed_bound (F : Frame κ) (hδ : Time.Margin F δ)
    (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hR : Meet.Trajectory.Growth l (fun s => Meet.Trajectory.layer (R s)))
    {p : Family ℕ X (Table.Map F.Tone)} (hp : BoundedCoeff l p) (i : ℕ) :
    ∃ D ≥ (0:ℝ), ∀ᶠ s in l, ∀ j : ℤ, (j.natAbs:ℝ) ≤ Meet.Weight.threshold w J s →
      ∀ x : X, ‖Time.discount F δ ^ j.natAbs •
        Lag.Clock.signed R p j s i (fun _ => x)‖ ≤ D * ‖x‖^i := by
  obtain ⟨D,hD,h⟩ := ((Lag.Ordinary.argument_growth hR).comp
    (Lag.Ordinary.past_growth hw hJ hp)) i _ (mul_pos hδ.pos (Real.log_pos F.period_gt))
  refine ⟨D,hD,?_⟩
  filter_upwards [h] with s hs j hj x
  have hd : 0 < Time.discount F δ ^ j.natAbs := pow_pos hδ.unit.1 _
  have hb : ‖Lag.Clock.signed R p j s i‖ ≤ D * (Time.discount F δ ^ j.natAbs)⁻¹ := by
    rw [Time.phase_cost,← Int.cast_abs,← Nat.cast_natAbs,mul_comm (j.natAbs:ℝ),← mul_assoc δ]
    simpa only [Lag.Ordinary.past,ite_eq_left hj,Lag.Clock.signed,Meet.Green.discount] using hs j
  rw [norm_smul_of_nonneg hd.le]
  refine (mul_le_mul_of_nonneg_left ((Meet.term_bound (Lag.Clock.signed R p j) i
    (fun _ => x) s).trans (mul_le_mul_of_nonneg_right hb (by positivity))) hd.le).trans_eq ?_
  rw [← mul_assoc,mul_left_comm _ D, mul_inv_cancel₀ hd.ne',mul_one]

theorem direct (hδ : Time.Margin F δ)
    (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hR : Meet.Trajectory.Growth l (fun s => Meet.Trajectory.layer (R s)))
    (hp : BoundedCoeff l p) (i : ℕ) :
    ∃ D ≥ (0:ℝ), ∀ᶠ s in l, ∀ n, i ≤ n → ∀ (x : X) (a : ℤ) (z : Flow.Family),
      ((stamp F (a,z)).natAbs:ℝ) ≤ Meet.Weight.threshold w J s →
      |coeff i (Read.word o u R p s n x a z)| ≤
        Flow.load F.ratio.val F.cost u.val z *
          exp (δ * (Time.height F z + (1+|(a:ℝ)|)*log F.period)) * (D * ‖x‖^i) := by
  have hb := (offset_eval (w := w) (l := l) (p := p) o u hδ.unit).bounded
  obtain ⟨C,hC,h⟩ := (hb i).exists_pos
  obtain ⟨D,hD,he⟩ := signed_bound F hδ hw hJ hR hp i
  refine ⟨C + ‖slope F u‖ * D,by positivity,?_⟩
  filter_upwards [h.bound,he] with s hs ht n hi x a z hj
  rw [norm_one,mul_one] at hs
  have h₀ := fee_pos u F hδ.unit.1 (a,z)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (fee_inverse u hδ a z) (by positivity))
  apply (le_inv_mul_iff₀ h₀).mpr
  rw [← abs_of_pos h₀,← abs_mul,Read.coeff_word o u R p s n x a z hi,← coordinate o u hδ.unit s i
    (fun _ => x) _ (a,z),← Real.norm_eq_abs,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (Table.norm_eval_le _ _).trans
      ((Meet.term_bound _ i (fun _ => x) s).trans (mul_le_mul_of_nonneg_right hs (by positivity)))
  let j := stamp F (a,z)
  let y := Lag.Clock.signed R p j s i (fun _ => x)
  have he' := (Table.norm_eval_le (slope F u (Time.discount F δ ^ j.natAbs • y)) (a,z)).trans
    (((slope F u).le_opNorm _).trans (mul_le_mul_of_nonneg_left (ht j hj x) (norm_nonneg _)))
  rw [map_smul,← mul_assoc] at he'
  exact he'

theorem bound (hδ : Time.Margin F δ)
    (m : ∀ k, Lag.Clock.Motion l w J k R d v) (_hf : Period.Forward l w J R v)
    (hp : BoundedCoeff l p) (_htp : Translates l w d p (fun s => p (s+1))) (i : ℕ) :
    ∃ D ≥ (0:ℝ), ∀ᶠ s in l, ∀ n, i ≤ n → ∀ (x : X) (a : ℤ) (z : Flow.Family),
      ((stamp F (a,z)).natAbs:ℝ) ≤ Meet.Weight.threshold w J s →
      |coeff i (Read.word o u R p s n x a z)| ≤
        Flow.load F.ratio.val F.cost u.val z *
          exp (δ * (Time.height F z + (1+|(a:ℝ)|)*log F.period)) * (D * ‖x‖^i) :=
  direct o u hδ (m 1).positive (m 1).common (m 1).growth hp i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift
end
