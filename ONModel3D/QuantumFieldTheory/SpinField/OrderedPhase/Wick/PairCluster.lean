module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Remainder
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Separated
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.TwoSlot
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.ClusterLimit

/-! Clustering after translating a selected set of slots. When a pair
contains the Laplace insertion, the derivative translates with it and
the limiting product is the corresponding term of the Wick expansion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology
open Critical (RealTest)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (shiftProbe shiftProbe_apply)

variable {N : ℕ+} {μ : FieldLaw N} {n : ℕ}

theorem Realized.tendsto_subword_pair (h : Realized μ) (s : Finset (Fin n))
    (f : Fin n → SpinTest N) (hf : ∀ k, HasCompactSupport (⇑(f k))) :
    Tendsto (fun z => wordPair μ (subword sᶜ f) ((subword s f).translate z))
      (cocompact (Point 2)) (𝓝 (h.data.splitMoment s f)) := by
  rw [h.data.splitMoment_apply, blockMoment_eq, blockMoment_eq, mul_comm]
  obtain ⟨_,_,_,he,hβ,hr,hR,hl⟩ := h
  simp only [wordPair_eq]
  exact spatial_cluster he hβ rfl hr hR hl (subword sᶜ f).test (subword s f).test
    (fun i => hf ((sᶜ).equivFin.symm i)) (fun i => hf (s.equivFin.symm i))

theorem Realized.tendsto_block_shift (h : Realized μ) (s : Finset (Fin n))
    (f : Fin n → SpinTest N) (hf : ∀ k, HasCompactSupport (⇑(f k))) :
    Tendsto (fun z => mixedMoment μ (fun k => if k ∈ s then spatialShift (-z) (f k) else f k))
      (cocompact (Point 2)) (𝓝 (h.data.splitMoment s f)) := by
  refine (h.tendsto_subword_pair s f hf).congr fun z => ?_
  apply integral_congr_ae
  filter_upwards with ω
  change (subword sᶜ f).read ω * (subword s (fun k => spatialShift (-z) (f k))).read ω =
    ∏ k, ω (if k ∈ s then spatialShift (-z) (f k) else f k)
  rw [subword_read, subword_read, ← Finset.prod_compl_mul_prod s]
  exact congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun k hk => by rw [ite_eq_right (Finset.mem_compl.mp hk)])
    (Finset.prod_congr rfl fun k hk => by rw [ite_eq_left hk])

private theorem shifted_pair_readings (a : Fin n → SpinSpace N) {i j : Fin n}
    (hij : i ≠ j) (f : Fin n → RealTest) (z : Point 2) :
    (fun k => if k ∈ ({i,j} : Finset (Fin n)) then
      spatialShift (-z) (readings a (laplaceTests i f) k) else readings a (laplaceTests i f) k) =
    readings a (laplaceTests i (Function.update (Function.update f i (shiftProbe z (f i)))
      j (shiftProbe z (f j)))) := by
  funext k
  by_cases hki : k = i
  · subst k
    apply SchwartzMap.ext
    intro x
    simp [readings, laplaceTests_self, hij, negativeLaplace_shiftProbe, spatialShift_apply,
      directionTest_apply, shiftProbe_apply, sub_eq_add_neg]
  by_cases hkj : k = j
  · subst k
    apply SchwartzMap.ext
    intro x
    simp [readings, laplaceTests_other hki, spatialShift_apply, directionTest_apply,
      shiftProbe_apply, sub_eq_add_neg]
  simp [readings, laplaceTests_other hki, hki, hkj]

theorem Realized.tendsto_twoSlot_insertion (h : Realized μ)
    (a : Fin n → SpinSpace N) {i j : Fin n} (hij : i ≠ j) (f : Fin n → RealTest)
    (hf : ∀ k, HasCompactSupport (⇑(f k))) (w : Point 2) (hw : w ≠ 0) :
    Tendsto (fun t : ℝ => twoSlot (h.data.insertion a i) hij f
      ((f i).compSubConstCLM ℝ (t • w)) ((f j).compSubConstCLM ℝ (t • w))) atTop
      (𝓝 (h.data.splitMoment {i,j} (readings a (laplaceTests i f)))) := by
  have ht : Tendsto (fun t : ℝ => t • w) atTop (cocompact (Point 2)) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    simp only [norm_smul]
    exact tendsto_norm_atTop_atTop.atTop_mul_const (norm_pos_iff.mpr hw)
  have hc (k) : HasCompactSupport (⇑(readings a (laplaceTests i f) k)) :=
    hasCompactSupport_directionTest _ (laplaceTests_compact hf i k)
  refine ((h.tendsto_block_shift {i,j} _ hc).comp ht).congr fun t => ?_
  rw [Function.comp_apply, twoSlot_apply, h.data.insertion_apply, h.data.moment_apply]
  exact congrArg (mixedMoment μ) (shifted_pair_readings a hij f (t • w))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick
end
