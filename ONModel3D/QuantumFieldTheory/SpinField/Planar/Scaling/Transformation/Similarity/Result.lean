module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Similarity.Rigid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Law

/-! The dilation law already includes the cell volume. Composing it with
the inverse similarity gives invariance of the field law, and hence of
the joint law of any family of observations. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Similarity

open Critical Critical.Interaction FirstZero Collision MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (JointDistribution)

variable {μ : FieldLaw 2} {Δ : ℝ} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

/-- Only regularity, reconstruction and the specified power law are needed. -/
theorem law_of_scales (hm : RegularLaw μ) (hw : Reconstructs μ M W) (hs : Scales μ Δ)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1) (b : Point 2) (r : Spacing) :
    μ.map (fun ω => ω.comp (test Q hQ b r Δ)) = μ := by
  let U := rigid Q hQ b
  let L := U.comp (inverse Q hQ b r)
  let T := test Q hQ b r Δ
  let c := r.val ^ (Δ - 3)
  have hU : Continuous (fun ω : Field 2 => ω.comp U) := (U.precomp ℝ).continuous
  have hL : Continuous (fun ω : Field 2 => ω.comp L) := (L.precomp ℝ).continuous
  have hT : Continuous (fun ω : Field 2 => ω.comp T) := (T.precomp ℝ).continuous
  have hD : Continuous (fun ω : Field 2 => ω.comp (Dilation.pull r)) :=
    ((Dilation.pull r).precomp ℝ).continuous
  have hd : μ.map (fun ω => ω.comp (Dilation.pull r)) = μ.map (fun ω => c • ω) := hs r
  have hu : μ.toMeasure.map (fun ω => ω.comp U) = μ.toMeasure :=
    congrArg ProbabilityMeasure.toMeasure (rigid_law Q hQ b hm hw)
  have hid : (fun ω : Field 2 => ω.comp L) ∘ (fun ω : Field 2 => ω.comp (Dilation.pull r)) =
      id := by
    funext ω
    apply ContinuousLinearMap.ext
    intro f
    exact congrArg ω (pull_rigid_inverse Q hQ b r f)
  have hmul : (fun ω : Field 2 => ω.comp L) ∘ (fun ω : Field 2 => c • ω) =
      (fun ω : Field 2 => ω.comp T) ∘ (fun ω : Field 2 => ω.comp U) := by
    funext ω
    apply ContinuousLinearMap.ext
    intro f
    change c • ω (U (inverse Q hQ b r f)) = ω (U (c • inverse Q hQ b r f))
    rw [map_smul, map_smul]
  have he := congrArg (fun ρ : FieldLaw 2 => ρ.toMeasure.map (fun ω => ω.comp L)) hd
  simp only [ProbabilityMeasure.toMeasure_map, Measure.map_map hL.measurable hD.measurable,
    Measure.map_map hL.measurable (continuous_const_smul c).measurable, hid, Measure.map_id,
    hmul] at he
  rw [← Measure.map_map hT.measurable hU.measurable, hu] at he
  exact ProbabilityMeasure.toMeasure_injective he.symm

variable {ν : State} {S : LatticeFamily} {z : UnitFn}

theorem law (h : Input ν S z μ Δ) (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1)
    (b : Point 2) (r : Spacing) :
    μ.map (fun ω => ω.comp (test Q hQ b r Δ)) = μ := by
  obtain ⟨M, W, hw⟩ := h.reconstructs
  exact law_of_scales (Ball.regular h) hw h.scales Q hQ b r

/-- The pointwise relation fixes the transformed tests uniquely. No compact
support or disjointness is required. -/
theorem map_eq (h : Input ν S z μ Δ) (Q : Matrix (Fin 3) (Fin 3) ℝ) (b : Point 2)
    (r : ℝ) (hQ : Q.transpose * Q = 1) (hr : 0 < r) {ι : Type*} (f g : ι → SpinTest 2)
    (hfg : ∀ i x, g i (r • Q.mulVec x + b) = r ^ (Δ - 3) • f i x) :
    μ.toMeasure.map (fun ω i => ω (f i)) = μ.toMeasure.map (fun ω i => ω (g i)) := by
  let s : Spacing := ⟨r, hr⟩
  have hg : g = fun i => test Q hQ b s Δ (f i) := funext fun i => eq_test Q hQ b s (hfg i)
  have hm : Measurable (fun ω : Field 2 => fun i => ω (f i)) :=
    Measurable.of_eval fun i => (continuous_eval_const (f i)).measurable
  have ht : Continuous (fun ω : Field 2 => ω.comp (test Q hQ b s Δ)) :=
    ((test Q hQ b s Δ).precomp ℝ).continuous
  have he := congrArg (fun ρ : FieldLaw 2 => ρ.toMeasure.map (fun ω i => ω (f i)))
    (law h Q hQ b s)
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_map hm ht.measurable] at he
  rw [hg]
  exact he.symm

theorem exists_test (h : Input ν S z μ Δ) (Q : Matrix (Fin 3) (Fin 3) ℝ) (b : Point 2)
    (r : ℝ) (hQ : Q.transpose * Q = 1) (hr : 0 < r) {n : ℕ} (f : Fin n → SpinTest 2) :
    ∃ g : Fin n → SpinTest 2, (∀ i x, g i (r • Q.mulVec x + b) = r ^ (Δ - 3) • f i x) ∧
      μ.toMeasure.map (fun ω i => ω (f i)) = μ.toMeasure.map (fun ω i => ω (g i)) := by
  let g := fun i => test Q hQ b ⟨r, hr⟩ Δ (f i)
  have hg (i x) : g i (r • Q.mulVec x + b) = r ^ (Δ - 3) • f i x :=
    test_apply Q hQ b ⟨r, hr⟩ Δ (f i) x
  exact ⟨g, hg, map_eq h Q b r hQ hr f g hg⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Similarity
