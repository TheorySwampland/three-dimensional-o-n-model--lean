module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Reduce
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Strip
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Conditional information in growing free cubes

The entropy of a fixed finite set converges to the entropy in the infinite
free state. Hence every bound for the infinite state holds in all large
cubes, uniformly over the subsets of a fixed window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard

open MeasureTheory Filter StatisticalMechanics
open NonGaussian (betaChi)
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Stress.Fixed.Construction.Displacement.Report (Layer.marginalEntropy Layer.cmi)
open Plane (sample)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {δ : ℝ} {J P P' Q Q' A V N : Finset Site}

/-- Logarithm of the window density as a continuous function of the state. -/
def logarithm (S : Finset Site) :
    C(ProbabilityMeasure (SpinConfiguration 2), C(QFTModel.ONModel3D.Pattern 2 S, ℝ)) :=
  ContinuousMap.curry ⟨fun p => Real.log (windowDensity 2 S (betaChi,p.1) p.2),by
    have h : Continuous fun p : ProbabilityMeasure (SpinConfiguration 2) ×
        QFTModel.ONModel3D.Pattern 2 S => windowDensity 2 S (betaChi,p.1) p.2 :=
      ContinuousEval.continuous_eval.comp
        (((windowDensity 2 S).continuous.comp (continuous_const.prodMk continuous_fst)).prodMk
          continuous_snd)
    exact h.log fun p => (windowDensity_pos _ _ _).ne'⟩

theorem sample_limit (hν : IsFreeBoundaryState betaChi ν) : Tendsto sample atTop (𝓝 ν) :=
  (isFreeBoundaryState_iff_tendsto _ _ (fun _ => PhaseDiagram.XY.aligned)).mp hν

theorem entropy_limit (hν : IsFreeBoundaryState betaChi ν) (S : Finset Site) :
    Tendsto (fun n => Prior.entropy (sample n) S) atTop (𝓝 (Layer.marginalEntropy ν S)) := by
  have hs := sample_limit hν
  let g (n : ℕ) : C(SpinConfiguration 2,ℝ) := (logarithm S (sample n)).comp ⟨read S,continuous_read S⟩
  let f : C(SpinConfiguration 2,ℝ) := (logarithm S ν).comp ⟨read S,continuous_read S⟩
  have hf := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hs (.mkOfCompact f)
  have hg : Tendsto (fun n => dist (logarithm S (sample n)) (logarithm S ν)) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp (((logarithm S).continuous.tendsto ν).comp hs)
  have hd (n) : |(∫ σ, g n σ ∂(sample n).toMeasure) - ∫ σ, f σ ∂(sample n).toMeasure| ≤
      dist (logarithm S (sample n)) (logarithm S ν) := by
    have hi (h : C(SpinConfiguration 2,ℝ)) : Integrable h (sample n).toMeasure :=
      h.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [← integral_sub (hi _) (hi _),← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const
      (C := dist (logarithm S (sample n)) (logarithm S ν)) (.of_forall fun σ => ?_)).trans_eq (by simp)
    rw [← dist_eq_norm]
    exact ContinuousMap.dist_apply_le_dist (f := logarithm S (sample n)) (g := logarithm S ν) (read S σ)
  have hl : Tendsto (fun n => ∫ σ, g n σ ∂(sample n).toMeasure) atTop (𝓝 (∫ σ, f σ ∂ν.toMeasure)) := by
    have h₀ : Tendsto (fun n => (∫ σ, g n σ ∂(sample n).toMeasure) - ∫ σ, f σ ∂(sample n).toMeasure)
        atTop (𝓝 0) := squeeze_zero_norm (fun n => hd n) hg
    simpa using h₀.add hf
  refine hl.neg.congr' ?_
  filter_upwards [eventually_subset_box (neighborhood S)] with n hn
  rw [Prior.Volume.entropy_interior hn]
  rfl

theorem cmi_limit (hν : IsFreeBoundaryState betaChi ν) (J P Q : Finset Site) :
    Tendsto (fun n => Prior.cmi (sample n) J P Q) atTop (𝓝 (Layer.cmi ν J P Q)) :=
  (((entropy_limit hν _).add (entropy_limit hν _)).sub (entropy_limit hν _)).sub (entropy_limit hν _)

theorem window_bound (hν : IsFreeBoundaryState betaChi ν) (V : Finset Site) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ J ⊆ V, ∀ P ⊆ V, ∀ Q ⊆ V,
      Prior.cmi (sample n) J P Q ≤ Layer.cmi ν J P Q + δ := by
  have h : ∀ᶠ n in atTop, ∀ q ∈ V.powerset ×ˢ V.powerset ×ˢ V.powerset,
      Prior.cmi (sample n) q.1 q.2.1 q.2.2 ≤ Layer.cmi ν q.1 q.2.1 q.2.2 + δ :=
    (eventually_all_finset _).mpr fun q _ =>
      (cmi_limit hν _ _ _).eventually_le_const (lt_add_of_pos_right _ hδ)
  filter_upwards [h] with n hn J hj P hp Q hq
  exact hn (J,P,Q) (by simp [hj,hp,hq])

/-- The part of the record outside A is given to the far side. -/
theorem release (hν : IsFreeBoundaryState betaChi ν) (hq : Q ⊆ Q')
    (hj : J \ A ⊆ Q') (hd : Disjoint P Q') :
    Layer.cmi ν J P Q ≤ Layer.cmi ν (J ∩ A) P Q' := by
  have hs := Recovery.Layer.submodular hν
  rw [Recovery.Layer.cmi_eq,Recovery.Layer.cmi_eq]
  have h := hs.cmi_le_chain (A := P) (B := J ∩ A) (C := J \ A) (D := Q) (by
    intro x hx
    obtain ⟨hx,hy⟩ := Finset.mem_inter.mp hx
    exact (Finset.disjoint_left.mp hd hx (hj hy)).elim)
  have he : J ∩ A ∪ J \ A = J := by
    ext x
    simp only [Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
    tauto
  rw [he] at h
  exact h.trans (hs.cmi_mono (Finset.Subset.refl P) (Finset.union_subset hj hq) hd)

theorem widen (hν : IsFreeBoundaryState betaChi ν) (hp : P ⊆ P') (hq : Q ⊆ Q')
    (hd : Disjoint P' Q') : Layer.cmi ν J P Q ≤ Layer.cmi ν J P' Q' := by
  rw [Recovery.Layer.cmi_eq,Recovery.Layer.cmi_eq]
  exact (Recovery.Layer.submodular hν).cmi_mono hp hq hd

theorem successive (ν : ProbabilityMeasure (SpinConfiguration 2)) (J P P' Q : Finset Site) :
    Layer.cmi ν J (P ∪ P') Q = Layer.cmi ν J P Q + Layer.cmi ν (J ∪ P) P' Q := by
  simp only [Layer.cmi,Finset.union_assoc]
  ring

theorem swap (ν : ProbabilityMeasure (SpinConfiguration 2)) (J P Q : Finset Site) :
    Layer.cmi ν J P Q = Layer.cmi ν J Q P := by
  simp only [Layer.cmi,Finset.union_right_comm J P Q]
  ring

theorem cmi_nonneg (hν : IsFreeBoundaryState betaChi ν) (h : Disjoint P Q) :
    0 ≤ Layer.cmi ν J P Q := by
  rw [Recovery.Layer.cmi_eq]
  exact (Recovery.Layer.submodular hν).cmi_nonneg_of_disjoint h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard
end
