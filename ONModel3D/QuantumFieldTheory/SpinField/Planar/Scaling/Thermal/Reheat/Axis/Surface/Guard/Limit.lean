module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Volume
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Thermodynamic limit for fixed sets of true spins in an arbitrary
row of the band. The resulting submodular law is also used with a
uniform choice of the subsets of a finite window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Detect.Displacement.Report (Layer.marginalEntropy Layer.cmi)
open scoped Topology

variable (β : Length.Band) {δ : ℝ} {J P P' Q Q' A : Finset Site}

/-- Logarithm of the window density as a continuous function of the state. -/
def logarithm (S : Finset Site) :
    C(ProbabilityMeasure (SpinConfiguration 2), C(QFTModel.ONModel3D.Pattern 2 S, ℝ)) :=
  ContinuousMap.curry ⟨fun p => Real.log (windowDensity 2 S (β,p.1) p.2),by
    have h : Continuous fun p : ProbabilityMeasure (SpinConfiguration 2) ×
        QFTModel.ONModel3D.Pattern 2 S => windowDensity 2 S (β,p.1) p.2 :=
      ContinuousEval.continuous_eval.comp
        (((windowDensity 2 S).continuous.comp (continuous_const.prodMk continuous_fst)).prodMk
          continuous_snd)
    exact h.log fun p => (windowDensity_pos _ _ _).ne'⟩

theorem sample_limit : Tendsto (sample β) atTop (𝓝 (XY.freeState β)) :=
  (isFreeBoundaryState_iff_tendsto _ _ (fun _ => XY.aligned)).mp
    (XY.freeState_free (Length.in_band β.property).1.le)

theorem entropy_limit (S : Finset Site) :
    Tendsto (fun n => Equator.Prior.entropy (sample β n) S) atTop
      (𝓝 (Layer.marginalEntropy β (XY.freeState β) S)) := by
  let ν := XY.freeState β
  have hs := sample_limit β
  let g (n : ℕ) : C(SpinConfiguration 2,ℝ) := (logarithm β S (sample β n)).comp ⟨read S,continuous_read S⟩
  let f : C(SpinConfiguration 2,ℝ) := (logarithm β S ν).comp ⟨read S,continuous_read S⟩
  have hf := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hs (.mkOfCompact f)
  have hg : Tendsto (fun n => dist (logarithm β S (sample β n)) (logarithm β S ν)) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp (((logarithm β S).continuous.tendsto ν).comp hs)
  have hd (n) : |(∫ σ, g n σ ∂(sample β n).toMeasure) - ∫ σ, f σ ∂(sample β n).toMeasure| ≤
      dist (logarithm β S (sample β n)) (logarithm β S ν) := by
    have hi (h : C(SpinConfiguration 2,ℝ)) : Integrable h (sample β n).toMeasure :=
      h.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [← integral_sub (hi _) (hi _),← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const
      (C := dist (logarithm β S (sample β n)) (logarithm β S ν)) (.of_forall fun σ => ?_)).trans_eq (by simp)
    rw [← dist_eq_norm]
    exact ContinuousMap.dist_apply_le_dist (f := logarithm β S (sample β n)) (g := logarithm β S ν) (read S σ)
  have hl : Tendsto (fun n => ∫ σ, g n σ ∂(sample β n).toMeasure) atTop (𝓝 (∫ σ, f σ ∂ν.toMeasure)) := by
    have h₀ : Tendsto (fun n => (∫ σ, g n σ ∂(sample β n).toMeasure) - ∫ σ, f σ ∂(sample β n).toMeasure)
        atTop (𝓝 0) := squeeze_zero_norm (fun n => hd n) hg
    simpa using h₀.add hf
  refine hl.neg.congr' ?_
  filter_upwards [eventually_subset_box (neighborhood S)] with n hn
  rw [Volume.entropy_interior β hn]
  rfl

theorem cmi_limit (J P Q : Finset Site) :
    Tendsto (fun n => Equator.Prior.cmi (sample β n) J P Q) atTop (𝓝 (information β J P Q)) :=
  (((entropy_limit β _).add (entropy_limit β _)).sub (entropy_limit β _)).sub (entropy_limit β _)

theorem window_bound (V : Finset Site) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ J ⊆ V, ∀ P ⊆ V, ∀ Q ⊆ V,
      Equator.Prior.cmi (sample β n) J P Q ≤ information β J P Q + δ := by
  have h : ∀ᶠ n in atTop, ∀ q ∈ V.powerset ×ˢ V.powerset ×ˢ V.powerset,
      Equator.Prior.cmi (sample β n) q.1 q.2.1 q.2.2 ≤ information β q.1 q.2.1 q.2.2 + δ :=
    (eventually_all_finset _).mpr fun q _ =>
      (cmi_limit β _ _ _).eventually_le_const (lt_add_of_pos_right _ hδ)
  filter_upwards [h] with n hn J hj P hp Q hq
  exact hn (J,P,Q) (by simp [hj,hp,hq])

theorem submodular : UniqueCFT.Entropy.Submodular (Layer.marginalEntropy β (XY.freeState β)) := by
  intro A B
  refine le_of_tendsto_of_tendsto ((entropy_limit β _).add (entropy_limit β _))
    ((entropy_limit β A).add (entropy_limit β B)) ?_
  filter_upwards [eventually_subset_box A,eventually_subset_box B] with n ha hb
  exact Volume.entropy_submodular β ha hb

theorem cmi_eq (J P Q : Finset Site) :
    information β J P Q = UniqueCFT.Entropy.cmi (Layer.marginalEntropy β (XY.freeState β)) P J Q := by
  rw [information,Layer.cmi,UniqueCFT.Entropy.cmi,Finset.union_comm P J]
  ring

/-- The part of the record outside A is given to the far side. -/
theorem release (hq : Q ⊆ Q')
    (hj : J \ A ⊆ Q') (hd : Disjoint P Q') :
    information β J P Q ≤ information β (J ∩ A) P Q' := by
  have hs := submodular β
  rw [cmi_eq,cmi_eq]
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

theorem widen (hp : P ⊆ P') (hq : Q ⊆ Q')
    (hd : Disjoint P' Q') : information β J P Q ≤ information β J P' Q' := by
  rw [cmi_eq,cmi_eq]
  exact (submodular β).cmi_mono hp hq hd

theorem successive (J P P' Q : Finset Site) :
    information β J (P ∪ P') Q = information β J P Q + information β (J ∪ P) P' Q := by
  simp only [information,Layer.cmi,Finset.union_assoc]
  ring

theorem swap (J P Q : Finset Site) :
    information β J P Q = information β J Q P := by
  simp only [information,Layer.cmi,Finset.union_right_comm J P Q]
  ring

theorem cmi_nonneg (h : Disjoint P Q) :
    0 ≤ information β J P Q := by
  rw [cmi_eq]
  exact (submodular β).cmi_nonneg_of_disjoint h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard
end
