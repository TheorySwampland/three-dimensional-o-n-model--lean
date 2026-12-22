module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing.Weighted
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh.Normalization
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Four.Free

/-! Same-color pairing at the free susceptibility threshold. First
remove the common finite cutoff at a fixed spacing. Then use the given
joint convergence, without extracting a sequence depending on the word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {F : Spacing → SpinConfiguration 2 → Field 2} {a : ℕ → Spacing}
  {μ : FieldLaw 2} {n : ℕ}

theorem opposite_of_free (hν : IsFreeBoundaryState betaChi ν) : OppositeAxes ν 0 1 := by
  rw [StatisticalMechanics.free_unique hν Threshold.free_at_chi]
  exact Bridge.freeState_opposite Threshold.betaChi_pos.le

/-- Equation (2) with the manuscript's dot-product convention for G.
Repeated sites, including a pair at distance zero, are allowed. -/
theorem spinMoment_bound (hν : IsFreeBoundaryState betaChi ν)
    (l : Fin n → Fin 2) (z : Fin n → Site) :
    0 ≤ spinMoment ν l z ∧
    spinMoment ν l z ≤ pairSum (sameColor l (fun i j => twoPoint ν (z j - z i) / 2)) Finset.univ := by
  have h := Mesh.input_of_free hν
  let S := Finset.univ.image z
  let c (i : Fin n) (x : Site) : ℝ := if x = z i then 1 else 0
  have hc (i) (x) (_ : x ∈ S) : 0 ≤ c i x := by unfold c; split <;> norm_num
  have he (i : Fin n) (σ : SpinConfiguration 2) (b : Fin (2 : ℕ+)) :
      weightedSpin S (c i) σ b = (σ (z i)).val b := by
    have hi : z i ∈ S := Finset.mem_image_of_mem z (Finset.mem_univ i)
    simp [weightedSpin_apply,c,ite_mul,hi]
  have hp : weightedPair ν S c = fun i j => twoPoint ν (z j - z i) / 2 := by
    funext i j
    simp only [weightedPair,he,h.symmetric.coordinate_pair h.reflected.stationary]
    rw [Threshold.twoPoint_eq]
    norm_num
  have hw := weighted_le_sameColor h.symmetric h.positive (opposite_of_free hν) hc l Finset.univ
  rw [hp] at hw
  refine ⟨h.positive n l z,le_trans (le_of_eq ?_) hw⟩
  exact integral_congr_ae (Eventually.of_forall fun σ =>
    Finset.prod_congr rfl fun i _ => (he i σ (l i)).symm)

theorem lattice_wordBound (hs : IsSpinSymmetric ν) (hp : HasPositiveSpinMoments ν)
    (ho : OppositeAxes ν 0 1) {hg : ∀ x, 0 ≤ spinTwoPoint ν x}
    (hF : IsLatticeField (varianceUnit ν hg) F) (b : Spacing) : WordBound (ν.map (F b)) where
  projection he f := Ratio.mixedMoment_eq_component hs hF b 0 he (f := f) (fun _ _ => rfl)
  comparison l f hf := by
    refine ⟨Ratio.mixedMoment_component_nonneg hp hF b l hf,?_⟩
    let c i := sampleCoeff ν b (f i)
    have hc (i) (x) : 0 ≤ c i x :=
      mul_nonneg (amplitude_pos hg (meshRadius_pos b)).le (hf i _)
    have ht (i j) : Tendsto (fun S => weightedPair ν S c i j) atTop
        (𝓝 (axisKernel (ν.map (F b)) f i j)) := by
      have hm := hF.mixedMoment_map ν b ![componentTest 0 (f i),componentTest 0 (f j)]
      simp only [mixedMoment,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at hm
      rw [axisKernel,hm]
      exact tendsto_cutoff_pair hF b 0 (f i) (f j)
    rw [hF.mixedMoment_map]
    exact le_of_tendsto_of_tendsto (tendsto_cutoff_product hF b l f)
      (tendsto_sameColor l ht Finset.univ) (Eventually.of_forall fun S =>
        weighted_le_sameColor hs hp ho (S := S) (c := c) (fun i x _ => hc i x) l Finset.univ)

theorem grid_wordBound (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F)
    {b : Spacing} (hb : b.val ≤ 1) : WordBound (ν.map (F b)) := by
  have h := Mesh.input_of_free hν
  rw [Mesh.eq_latticeField h.positive.twoPoint_nonneg hF hb]
  exact lattice_wordBound h.symmetric h.positive (opposite_of_free hν) (isLatticeField _) b

/-- The same field law and the same mesh as the original mixed-moment limit. -/
theorem limit_wordBound (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F)
    (ha : Vanishing a) (hl : HasFieldLimit atTop (fun j => ν.map (F (a j))) μ) :
    WordBound μ :=
  WordBound.of_tendsto hl ((Tendsto.eventually_le_const zero_lt_one ha).mono
    fun _ hb => grid_wordBound hν hF hb)

theorem mixedMoment_bound (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F)
    (ha : Vanishing a) (hl : HasFieldLimit atTop (fun j => ν.map (F (a j))) μ)
    (l : Fin n → Fin 2) {f : Fin n → RealTest} (hf : ∀ i x, 0 ≤ f i x) :
    0 ≤ mixedMoment μ (fun i => componentTest (l i) (f i)) ∧
    mixedMoment μ (fun i => componentTest (l i) (f i)) ≤
      wickMoment μ (fun i => componentTest (l i) (f i)) :=
  (limit_wordBound hν hF ha hl).wick l hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing
end
