module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Measurable.Evidence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Measurable.Fresh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Residue.Weight

/-! The bounded log likelihood of fresh magnetic observations on a thermal row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Measurable

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Measurable

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open UniqueCFT.Entropy
open Budget.Trial Budget.Trial.Magnetic

variable {ν : Channel.State} {X : ℝ} {U J P : Finset Site} {D : Finset White.Tag}
    {A : Finset Magnetic.Tag} {p : Magnetic.Sample}

/-- The likelihood of all windows between two fixed powers. -/
theorem evidence_bounds (ν : Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset White.Tag)
    (A : Finset Magnetic.Tag) (p : Magnetic.Sample) :
    (1 / 2 : ℝ) ^ A.card ≤ Trial.Magnetic.evidence β ν X U J D A p ∧
      Trial.Magnetic.evidence β ν X U J D A p ≤ (3 / 2 : ℝ) ^ A.card := by
  have hi : Integrable (fun σ : Channel.Field => factor A ((σ,p.1.2),p.2))
      (Trial.Magnetic.state β ν X U J D ∅ p).toMeasure :=
    (continuous_factor A p).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [Trial.Magnetic.evidence_eq]
  constructor
  · simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono (integrable_const _) hi fun σ => (factor_bounds A ((σ,p.1.2),p.2)).1
  · simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono hi (integrable_const _) fun σ => (factor_bounds A ((σ,p.1.2),p.2)).2

theorem log_evidence_bound (ν : Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset White.Tag)
    (A : Finset Magnetic.Tag) (p : Magnetic.Sample) :
    |Real.log (Trial.Magnetic.evidence β ν X U J D A p)| ≤ A.card * Real.log 2 := by
  obtain ⟨h₁,h₂⟩ := evidence_bounds (β := β) ν X U J D A p
  have h₀ := Trial.Magnetic.evidence_pos (β := β) ν X U J D A p
  have h₃ : Real.log ((1 / 2 : ℝ) ^ A.card) = -(A.card * Real.log 2) := by
    rw [Real.log_pow,one_div,Real.log_inv,mul_neg]
  have h₄ : Trial.Magnetic.evidence β ν X U J D A p ≤ (2 : ℝ) ^ A.card :=
    h₂.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  refine abs_le.mpr ⟨h₃.symm.trans_le (Real.log_le_log (by positivity) h₁),?_⟩
  exact (Real.log_le_log h₀ h₄).trans_eq (Real.log_pow _ _)

variable (β) in
/-- The logarithm of the ratio after and before the spins P are revealed. -/
def gain (ν : Channel.State) (X : ℝ) (U J P : Finset Site) (D : Finset White.Tag)
    (A : Finset Magnetic.Tag) (p : Magnetic.Sample) : ℝ :=
  Real.log (Trial.Magnetic.evidence β ν X U (J ∪ P) D A p / Trial.Magnetic.evidence β ν X U J D A p)

theorem gain_bound (ν : Channel.State) (X : ℝ) (U J P : Finset Site) (D : Finset White.Tag)
    (A : Finset Magnetic.Tag) (p : Magnetic.Sample) :
    |gain β ν X U J P D A p| ≤ 2 * (A.card * Real.log 2) := by
  rw [gain,Real.log_div (Trial.Magnetic.evidence_pos ..).ne' (Trial.Magnetic.evidence_pos ..).ne',two_mul]
  exact (abs_sub _ _).trans (add_le_add (log_evidence_bound ..) (log_evidence_bound ..))

private theorem labels_empty (L : Finset Label) : labels L ∅ = old L := by
  simp [labels,fresh]

private theorem conditional_windows (U J : Finset Site) (D : Finset White.Tag)
    (A : Finset Magnetic.Tag) (p : Magnetic.Sample) :
    Trial.Magnetic.conditional β ν X U (old (White.labels J D)) (fresh A) p = Trial.Magnetic.evidence β ν X U J D A p := by
  have h₁ : Trial.Magnetic.likelihood β ν X U (old (White.labels J D) ∪ fresh A) p = Trial.Magnetic.density β ν X U J D A p :=
    Trial.Magnetic.likelihood_labels ν X U J D A p
  have h₂ : Trial.Magnetic.likelihood β ν X U (old (White.labels J D)) p = Trial.Magnetic.density β ν X U J D ∅ p := by
    rw [← labels_empty]
    exact Trial.Magnetic.likelihood_labels ν X U J D ∅ p
  rw [Trial.Magnetic.conditional,h₁,h₂,Trial.Magnetic.evidence]

/-- The information of all windows as one bounded mean. -/
theorem cmi_windows (hν : ResamplesWindow β U ν) (X : ℝ)
    (hp : P ⊆ U) (hj : J ⊆ U) (hd : ∀ i ∈ D, i.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U) :
    cmi (Magnetic.H ν X) (old (truth P)) (old (White.labels J D)) (fresh A) =
      ∫ p, gain β ν X U J P D A p ∂Magnetic.law ν X A := by
  have h₀ : ∀ j ∈ (∅ : Finset Magnetic.Tag), j.2.1 ⊆ U := fun j hj => absurd hj (notMem_empty j)
  have hi := inside_record hj hd h₀
  rw [labels_empty] at hi
  have hb : (old (truth P) ∪ old (White.labels J D) ∪ fresh A).toRight ⊆ A := by
    rw [← old_union]
    exact (labels_right _ _).le
  have ht : old (truth P) ∪ old (White.labels J D) = old (White.labels (J ∪ P) D) := by
    have h := truth_record P J D ∅
    rwa [labels_empty,labels_empty] at h
  rw [Trial.Magnetic.cmi_log X hν (inside_truth.mpr hp) hi (inside_fresh.mpr ha) (old_fresh ..) hb]
  simp only [ht,conditional_windows]
  rfl

end

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open UniqueCFT.Entropy
open Budget.Trial Budget.Trial.Magnetic

variable {W : Finset Site} {D : Finset White.Tag} {c : ℝ}

variable {T : Type} [MeasurableSpace T] {v : T → Site → ℝ}

theorem measurable_fixed_density (ν : Channel.State) (X : ℝ) (U J : Finset Site)
    (A : Finset Magnetic.Tag) (hn : ∀ t, ∀ z ∈ W, (z,v t z) ∉ D)
    (hv : ∀ z ∈ W, Measurable fun t => v t z) :
    Measurable fun q : T × Magnetic.Sample =>
      Trial.Magnetic.density β ν X U J (D ∪ tags W (v q.1)) A (Measurable.fixed D c q.2) := by
  let F (r : (T × Magnetic.Sample) × Pattern 2 (U \ J)) : Magnetic.Sample :=
    Magnetic.fill (U \ J) (Measurable.fixed D c r.1.2,r.2)
  have hF : Measurable F := (Magnetic.measurable_fill (U \ J)).comp
    (((measurable_fixed D c).comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
  have hσ : Measurable fun r => (F r).1.1 := (measurable_fst.comp measurable_fst).comp hF
  have he (z : Site) (hz : z ∈ W) :
      Measurable fun r => Ramp.White.entry X (z,v r.1.1 z) (F r).1 := by
    have h₀ (r : (T × Magnetic.Sample) × Pattern 2 (U \ J)) :
        (F r).1.2 (z,v r.1.1 z) = r.1.2.1.2 (z,c) := by
      change r.1.2.1.2 (if (z,v r.1.1 z) ∈ D then (z,v r.1.1 z) else (z,c)) = _
      rw [ite_eq_right (hn r.1.1 z hz)]
    unfold Ramp.White.entry White.score
    simp only [h₀]
    refine Finset.measurable_fun_sum _ fun k _ => ?_
    have h₁ : Measurable fun r : (T × Magnetic.Sample) × Pattern 2 (U \ J) =>
        Real.sqrt (v r.1.1 z / X) * Channel.signal z (F r).1.1 k :=
      (((hv z hz).comp (measurable_fst.comp measurable_fst)).div_const X).sqrt.mul
        ((measurable_pi_apply k).comp ((Channel.continuous_signal z).measurable.comp hσ))
    have h₂ : Measurable fun r : (T × Magnetic.Sample) × Pattern 2 (U \ J) =>
        r.1.2.1.2 (z,c) k :=
      (measurable_pi_apply k).comp ((measurable_pi_apply (z,c)).comp
        (measurable_snd.comp (measurable_fst.comp (measurable_snd.comp measurable_fst))))
    exact (h₁.mul h₂).sub ((h₁.pow_const 2).div_const 2)
  have hs (t : T) (p : White.Sample) : (∑ j ∈ D ∪ tags W (v t), Ramp.White.entry X j p) =
      (∑ j ∈ D, Ramp.White.entry X j p) + ∑ z ∈ W, Ramp.White.entry X (z,v t z) p := by
    have hd : Disjoint D (tags W (v t)) := disjoint_left.mpr fun j hj ht => by
      obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
      exact hn t z hz hj
    rw [sum_union hd]
    exact congrArg (_ + ·) (sum_image fun _ _ _ _ h => congrArg Prod.fst h)
  have hw : Measurable fun r => Trial.Magnetic.weight β ν X U (D ∪ tags W (v r.1.1)) A (F r) := by
    simp only [Trial.Magnetic.weight,White.weight,hs]
    exact (((Budget.continuous_actual ν U).measurable.comp hσ).mul
      ((Finset.measurable_fun_sum D fun j _ =>
        (White.measurable_entry X j).comp (measurable_fst.comp hF)).add
          (Finset.measurable_fun_sum W he)).exp).mul ((measurable_factor A).comp hF)
  exact (hw.stronglyMeasurable.integral_prod_right' (ν := reference 2 (U \ J))).measurable

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Measurable
end
