module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Free
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Quantize

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Code

/-! A bounded field variable measurable on a prescribed exterior
region can be approximated by one finite decision in that region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical BoundedContinuousFunction

variable {Q : FieldLaw 2} {y : Field 2 → ℝ}
open Recovery.Smooth QFTInfra.Foundation
open Recovery (location)

variable {V : Set (Point 2)}

def exteriorTest (G : Decision (Exterior.Window V)) : Field 2 →ᵇ ℝ :=
  .ofNormedAddCommGroup (fun ω => G.read (Exterior.record V ω))
    (G.continuous.comp (continuous_pi fun _ => continuous_eval_const _))
    1 (fun _ => (Real.norm_of_nonneg (G.bound _).1).trans_le (G.bound _).2)

private theorem table_score {n : ℕ} {b : Field 2 → Fin n} {f : Fin n → ℝ}
    (hb : Measurable b) (hs : Seen Q V b) (hf : ∀ k, f k ∈ Set.Icc (0:ℝ) 1)
    (s : Finset (Fin n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : Decision (Exterior.Window V), (∫ ω, |{ξ | b ξ ∈ s}.indicator (f ∘ b) ω -
      exteriorTest G ω| ∂Q.toMeasure) < ε := by
  induction s using Finset.induction_on generalizing ε with
  | empty =>
    let Z : Decision (Exterior.Window V) := ⟨0,Fin.elim0,0,fun _ => ⟨le_rfl,zero_le_one⟩⟩
    have hz (ω) : exteriorTest Z ω = 0 := rfl
    exact ⟨Z,by simpa [hz] using hε⟩
  | @insert k s hk ih =>
    obtain ⟨G,hg⟩ := ih (half_pos hε)
    obtain ⟨F,he⟩ := hs.event k (half_pos hε)
    let X := fun t : Finset (Fin n) => {ξ | b ξ ∈ t}.indicator (f ∘ b)
    let Z := {ξ | b ξ = k}.indicator (1 : Field 2 → ℝ)
    have hi : Integrable (f ∘ b) Q.toMeasure :=
      .of_bound ((measurable_of_finite f).comp hb).aestronglyMeasurable 1
        (.of_forall fun _ => (Real.norm_of_nonneg (hf _).1).trans_le (hf _).2)
    have hx (t) : Integrable (X t) Q.toMeasure := hi.indicator (hb t.measurableSet)
    have hz : Integrable Z Q.toMeasure :=
      (integrable_const _).indicator (hb (measurableSet_singleton k))
    have hu := ((hx s).sub' ((exteriorTest G).integrable _)).abs
    have hv := (hz.sub' ((exteriorTest F).integrable _)).abs
    refine ⟨slide G F (f k),?_⟩
    have ha := add_lt_add hg he
    change (∫ ω, |X s ω - exteriorTest G ω| ∂Q.toMeasure) +
      (∫ ω, |Z ω - exteriorTest F ω| ∂Q.toMeasure) < _ at ha
    rw [← integral_add hu hv,add_halves] at ha
    refine lt_of_le_of_lt (integral_mono (((hx (insert k s)).sub
      ((exteriorTest (slide G F (f k))).integrable _)).abs) (hu.add hv) fun ω => ?_) ha
    change |X (insert k s) ω - (slide G F (f k)).read (Exterior.record V ω)| ≤
      |X s ω - exteriorTest G ω| + |Z ω - exteriorTest F ω|
    rw [read_slide]
    refine clip _ _ _ _ _ ?_ (hf k) ?_ _
    · unfold X
      by_cases h : ω ∈ {ξ | b ξ ∈ insert k s}
      · rw [Set.indicator_of_mem h]
        exact hf _
      rw [Set.indicator_of_notMem h]
      exact ⟨le_rfl,zero_le_one⟩
    by_cases h : b ω = k
    · simp [X,Z,h,hk]
    by_cases hh : b ω ∈ s <;> simp [X,Z,h,hh]

theorem Seen.score (hs : Seen Q V y) (hy : Measurable y)
    (hb : ∀ ω, y ω ∈ Set.Icc (0:ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : Decision (Exterior.Window V), (∫ ω, |y ω - exteriorTest G ω| ∂Q.toMeasure) < ε := by
  obtain ⟨n,r,f,hr,hf,he⟩ := quantize (half_pos hε)
  obtain ⟨G,hg⟩ := table_score (hr.comp hy) (hs.comp hr) hf Finset.univ (half_pos hε)
  simp only [Finset.mem_univ,Set.ofPred_true,Set.indicator_univ] at hg
  have hi : Integrable y Q.toMeasure := .of_bound hy.aestronglyMeasurable 1
    (.of_forall fun ω => (Real.norm_of_nonneg (hb ω).1).trans_le (hb ω).2)
  have ht : Integrable (f ∘ r ∘ y) Q.toMeasure :=
    .of_bound ((measurable_of_finite f).comp (hr.comp hy)).aestronglyMeasurable 1
      (.of_forall fun _ => (Real.norm_of_nonneg (hf _).1).trans_le (hf _).2)
  have hx := (exteriorTest G).integrable Q.toMeasure
  have hc : Integrable (fun _ : Field 2 => ε/2) Q.toMeasure := integrable_const _
  refine ⟨G,lt_of_le_of_lt (integral_mono (hi.sub hx).abs
    (hc.add (ht.sub hx).abs) (fun ω => (abs_sub_le ..).trans
      (add_le_add (he _ (hb ω)).le le_rfl))) ?_⟩
  rw [integral_add' hc (ht.sub hx).abs,integral_const,probReal_univ,one_smul]
  exact (add_lt_add_right hg _).trans_eq (add_halves ε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
