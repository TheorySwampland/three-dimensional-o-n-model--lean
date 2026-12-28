module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Scaled
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Rescale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Ordered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Survey

/-! # Uniform first and second rigid-motion controls on a two-grid survey -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology


open QFTInfra.Foundation Chain.Variation


def motionRate (k : ℕ) (W : Grid.Window) :=
  min (rate k W) (Signal.rate (sampleVariance k (profilePrice W k)))

def motionBudget (k : ℕ) (W : Grid.Window) :=
  max (budget k W) (max 2 (sampleVariance k (profilePrice W k)))

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law}
    {ω : Sample} {k : Label} {S : Finset Label}

theorem motionRate_pos (m : ℕ) : 0 < motionRate m W :=
  lt_min (rate_pos W m) (Signal.rate_pos _)

theorem motionBudget_one (m : ℕ) : 1 ≤ motionBudget m W :=
  (budget_one W m).trans (le_max_left _ _)

theorem survey_drive (ν : Grid.Law) (r : ℕ) (ω : Sample) (k : Label)
    (S : Finset Label) (j i : ↥S) (a : Chain.Label) (t : Fin 2) :
    (N.surveyData W ν r ω k S j).drive i (Chain.probe a) t =
      Chain.Variation.sample ν r N.k (N.length i.val.1) (N.height ω i) (N.point ω i) t
        (scaledFirst W N.k ω.1 ((N.survey W ν r ω k S j).pos i)
          (N.length k.1 / N.length i.val.1) a) := by
  rw [scaledFirst_basis, map_sum, WindowData.drive]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul, mul_smul]
  rfl

theorem relative_length (hc : N.Comparable) (b d : Bool) :
    |N.length b / N.length d| ≤ 2 := by
  rw [abs_of_pos (div_pos (N.length_pos b) (N.length_pos d))]
  exact (div_le_iff₀ (N.length_pos d)).mpr (hc b d)

theorem controlled_survey_div (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (hs : S ⊆ insert k (N.patch ω k)) (r : ℕ) (j : ↥S) :
    let c := motionRate N.k W
    let B := motionBudget N.k W
    let M := N.depth k.1
    (∀ i, Posterior.Controlled ν c B ((N.survey W ν r ω k S j).signal i)) ∧
    (∀ i a t, Posterior.Controlled ν c B (fun σ =>
      (N.surveyData W ν r ω k S j).drive i (Chain.probe a) t σ / M)) ∧
    (∀ i a b t, Posterior.Controlled ν c B (fun σ =>
      (N.surveyAcceleration W ν r ω k S j).change i a b t σ / M^2)) := by
  have hd := N.depth_one k.1
  have ha := (motionRate_pos W N.k).le
  have hpos := N.survey_pos W ν r hs j
  refine ⟨fun i => ?_, fun i a t => ?_, fun i a b t => ?_⟩
  · exact ((N.survey_regular W hν hc r ω k S j).signal ν (Or.inl rfl) i).weaken
      ha (min_le_left _ _) (le_max_left _ _)
  · simp only [N.survey_drive]
    exact (controlled_first_div hν N.hk (N.length_four i.val.1) (N.height_le ω i)
      (r := r) (Or.inl rfl) W ω.1 (N.relative_length hc k.1 i.val.1) hd
      (hpos i) a (N.point ω i) t).weaken ha (min_le_right _ _) (le_max_right _ _)
  · exact (controlled_second_div hν N.hk (N.length_four i.val.1) (N.height_le ω i)
      (r := r) (Or.inl rfl) W ω.1 (N.relative_length hc k.1 i.val.1) hd
      (hpos i) a b (N.point ω i) t).weaken ha (min_le_right _ _) (le_max_right _ _)

theorem controlled_survey (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (hs : S ⊆ insert k (N.patch ω k)) (r : ℕ) (j : ↥S) :
    let c := motionRate N.k W / (N.depth k.1)^4
    let B := motionBudget N.k W * (N.depth k.1)^4
    (∀ i, Posterior.Controlled ν c B ((N.survey W ν r ω k S j).signal i)) ∧
    (∀ i a t, Posterior.Controlled ν c B
      ⇑((N.surveyData W ν r ω k S j).drive i (Chain.probe a) t)) ∧
    (∀ i a b t, Posterior.Controlled ν c B
      ⇑((N.surveyAcceleration W ν r ω k S j).change i a b t)) := by
  obtain ⟨h₀, h₁, h₂⟩ := N.controlled_survey_div W hν hc hs r j
  have hM := N.depth_one k.1
  have ha := (motionRate_pos W N.k).le
  have hb := zero_le_one.trans (motionBudget_one W N.k)
  have hd : (N.depth k.1)^2 ≤ (N.depth k.1)^4 :=
    pow_le_pow_right₀ hM (by decide)
  refine ⟨fun i => (h₀ i).weaken (by positivity)
    (div_le_self ha (one_le_pow₀ hM)) (le_mul_of_one_le_right hb (one_le_pow₀ hM)),
    fun i a t => ?_, fun i a b t => ?_⟩
  · exact ((h₁ i a t).of_div hM hb).weaken (by positivity)
      (div_le_div_of_nonneg_left ha (by positivity) hd) (mul_le_mul_of_nonneg_left hd hb)
  · have hh := (h₂ i a b t).of_div (one_le_pow₀ hM) hb
    rw [← pow_mul] at hh
    exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
