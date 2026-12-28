module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Reflection.Motion

/-! Reflected lattice products stay in the positive half-space on a
sufficiently fine mesh when the physical widths are sufficiently small. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Reflection

open Critical Scaling NonGaussian Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open ScalarStressKernel
open Fixed Fixed.Construction
open Fixed.Shell.Visitor (physical width ratio)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {Δ B r : ℝ} {m n : ℕ}

def steps (r : ℝ) (j : ℕ) : ℕ+ := width (r / Real.sqrt 2) (integerMesh j)

def word (z : Spacing → Spacing) (Δ B r : ℝ) (j : ℕ) (w : PositiveWord 2 (Fin 2)) :
    Observable :=
  fun σ => ∏ i, factor z Δ B r j (w.label i) (meshSite j (w.point i)) σ

def sites (r : ℝ) (j : ℕ) (w : PositiveWord 2 (Fin 2)) : Finset Site :=
  Finset.univ.biUnion fun i => (box (steps r j).val).image fun v => meshSite j (w.point i) + v

theorem factor_continuous (z : Spacing → Spacing) (Δ B r : ℝ) (j : ℕ) (l : Fin 2 ⊕ Tensor)
    (x : Site) : Continuous (factor z Δ B r j l x) := by
  cases l with
  | inl i =>
    have hc : Continuous (fun σ : SpinConfiguration 2 => (σ x).val) :=
      (continuous_apply x).subtypeVal
    exact continuous_const.mul ((EuclideanSpace.proj i).continuous.comp hc)
  | inr A =>
    exact (Shell.Visitor.physical_continuous Δ B z (integerMesh j) (steps r j)
      (Splitting.symmetricPart A)).comp (continuous_pi fun v => continuous_apply (x + v))

theorem word_continuous (z : Spacing → Spacing) (Δ B r : ℝ) (j : ℕ)
    (w : PositiveWord 2 (Fin 2)) : Continuous (word z Δ B r j w) :=
  continuous_finsetProd _ fun _ _ => factor_continuous ..

theorem factor_local (z : Spacing → Spacing) (Δ B r : ℝ) (j : ℕ) (l : Fin 2 ⊕ Tensor)
    (x : Site) {σ τ : SpinConfiguration 2}
    (he : ∀ v ∈ box (steps r j).val, σ (x + v) = τ (x + v)) :
    factor z Δ B r j l x σ = factor z Δ B r j l x τ := by
  cases l with
  | inl i =>
    have h₀ : 0 ∈ box (steps r j).val := by simp [box, Fintype.mem_piFinset]
    have h := he 0 h₀
    rw [add_zero] at h
    simp only [factor, h]
  | inr A =>
    exact Shell.Visitor.physical_local Δ B z (integerMesh j) (steps r j)
      (Splitting.symmetricPart A) (fun v hv => he v hv)

theorem word_local (z : Spacing → Spacing) (Δ B r : ℝ) (j : ℕ) (w : PositiveWord 2 (Fin 2)) :
    DependsOn (word z Δ B r j w) (sites r j w : Set Site) := by
  intro σ τ h
  refine Finset.prod_congr rfl fun i hi => factor_local z Δ B r j _ _ (fun v hv => ?_)
  exact h _ (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image.mpr ⟨v,hv,rfl⟩⟩)

theorem clears {y : Point 2} (hy : 0 < y 0) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ j in atTop, ((steps r j).val : ℤ) < meshSite j y 0 := by
  have ht : Tendsto (fun r : ℝ => r / Real.sqrt 2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_div, id_eq] using (tendsto_id.mono_left (nhdsWithin_le_nhds
      (a := (0:ℝ)) (s := Set.Ioi 0))).div_const (Real.sqrt 2)
  filter_upwards [self_mem_nhdsWithin, ht.eventually_lt_const hy] with r hr hr'
  have hpos : 0 < r := hr
  have hv := Shell.Visitor.spread_tendsto integerMesh_vanishing
    (div_pos hpos (by positivity : 0 < Real.sqrt 2))
  have hp := tendsto_pi_nhds.mp (tendsto_meshSite y) 0
  filter_upwards [hv.eventually_lt hp hr'] with j hj
  change (integerMesh j).val * ((steps r j).val : ℝ) <
    (integerMesh j).val * (meshSite j y 0 : ℝ) at hj
  have he := lt_of_mul_lt_mul_left hj (integerMesh j).property.le
  exact_mod_cast he

theorem sites_positive (w : PositiveWord 2 (Fin 2)) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ j in atTop, ∀ v ∈ sites r j w, 0 < v 0 := by
  have hs := eventually_all.mpr fun i => clears (w.positive i)
  filter_upwards [hs] with r hr
  filter_upwards [eventually_all.mpr hr] with j hj v hv
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨h₀, _⟩ := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hs 0)
  rw [Pi.add_apply]
  linarith [hj i]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Reflection
end
