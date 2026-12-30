module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Split.Row
import Mathlib.Tactic.Positivity

/-! A first moment bound fixes a common grid for all smaller
tiles with the same number of rows. Uniformity holds for every
subsequent refinement of the grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Split

open MeasureTheory Metric Filter
open Recovery.Letter (Window Sensor)
open Recovery.Letter.Quantize (Plan)
open Recovery.Layer.Match.Stair (Region)
open Draw (loss Rebuild)
local notation "Ω" => SpinConfiguration 2

variable {I : Type} [Fintype I] [DecidableEq I] {s : ℕ} {δ M : ℝ}

def code {c : Site} {L : ℕ} (hs : 0 < s) (X : Window (I × Fin 2 → ℝ) c L) :
    Sensor (Digits s I) c L :=
  X.sensor (plain hs) (F := fun u _ => u) measurable_fst

def Sufficient (I : Type) [Fintype I] [DecidableEq I] (M δ : ℝ) (s : ℕ) : Prop :=
  ∀ (hs : 0 < s) (μ : ProbabilityMeasure Ω) (X : Ω → I × Fin 2 → ℝ),
    Integrable (fun σ => ‖X σ‖) μ.toMeasure → (∫ σ, ‖X σ‖ ∂μ.toMeasure) ≤ M →
    (∫ σ, loss ((plain hs).partition _).decoder (symbol hs (X σ)) (fun _ => X σ)
      ∂μ.toMeasure) ≤ δ

theorem sufficiently_fine (I : Type) [Fintype I] [DecidableEq I] (hM : 0 ≤ M) (hδ : 0 < δ) :
    ∀ᶠ s : ℕ in atTop, Sufficient I M δ s := by
  let B := (2*M+1)/(δ/2)
  have hB : 0 < B := by unfold B; positivity
  let U := ↥(closedBall (0 : I × Fin 2 → ℝ) B)
  have : CompactSpace U := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let F := fun u : U => fun _ : Unit => u.val
  have hF : Continuous (Function.uncurry F) := continuous_subtypeVal.comp continuous_fst
  obtain ⟨R,d,hR,hd,h⟩ := Recovery.Letter.Quantize.uniform hF (half_pos hδ)
  have ht : Tendsto (fun s : ℕ => (s:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_gt_atTop (R+1)),ht.eventually
    (eventually_gt_atTop d⁻¹)] with s hr ht'
  intro hs μ X hi hx
  have hp : (plain hs).Accurate R d := by
    refine ⟨fun x y _ => ?_,hr,(inv_lt_comm₀ (Nat.cast_pos.mpr hs) hd).mpr ht'⟩
    rwa [Subsingleton.elim x y,dist_self]
  have hu := hi.const_mul (2/B)
  refine (integral_mono_of_nonneg (.of_forall fun _ => Draw.loss_nonneg ..)
    ((integrable_const (δ/2)).add hu) (.of_forall fun σ => ?_)).trans ?_
  · change (((plain hs).partition (I × Fin 2)).loss (fun _ => X σ)) ≤ δ/2 + 2/B * ‖X σ‖
    by_cases hb : ‖X σ‖ ≤ B
    · refine (h ((plain hs).partition _) hp.close
        ⟨X σ,mem_closedBall.mpr (by rwa [dist_zero_right])⟩).trans ?_
      exact le_add_of_nonneg_right (by positivity)
    have h' := mul_le_mul_of_nonneg_left (le_of_not_ge hb) (show 0 ≤ 2/B by positivity)
    rw [div_mul_cancel₀ _ hB.ne'] at h'
    exact ((((plain hs).partition _).loss_max measurable_const).trans h').trans
      (le_add_of_nonneg_left (half_pos hδ).le)
  rw [integral_add' (integrable_const (δ/2)) hu,integral_const,probReal_univ,one_smul,integral_const_mul]
  have hb : 2/B*M ≤ δ/2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hB]
    unfold B
    rw [mul_div_cancel₀ _ (half_pos hδ).ne']
    exact le_add_of_nonneg_right zero_le_one
  exact (add_le_add le_rfl ((mul_le_mul_of_nonneg_left hx (by positivity)).trans hb)).trans_eq
    (add_halves δ)

def Sufficient.rebuild {c : Site} {L : ℕ} (h : Sufficient I M δ s) (hs : 0 < s)
    (X : Window (I × Fin 2 → ℝ) c L) (hi : ∀ (μ : ProbabilityMeasure Ω) (i : Site),
      Region μ c L i → Integrable (fun σ => ‖X.read i σ‖) μ.toMeasure ∧
      (∫ σ, ‖X.read i σ‖ ∂μ.toMeasure) ≤ M) :
    Rebuild (code hs X) (Measure.dirac ()) (fun i σ _ => X.read i σ) δ where
  decoder _ := ((plain hs).partition _).decoder
  joint i := (X.measurable i).comp measurable_fst
  blank := symbol hs 0
  silent _ := Draw.zero_loss ((plain hs).partition _)
  bound := fun {μ i} hμ => h hs μ (X.read i) (hi μ i hμ).1 (hi μ i hμ).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Split
end
