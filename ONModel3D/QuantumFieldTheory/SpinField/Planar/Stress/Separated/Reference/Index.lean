module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reference.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Change.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Resolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Magnetic.Mesh

/-!
# Changing the index of the inverse-integer mesh

A reindexed sequence may repeat a mesh or skip arbitrary blocks. On a
strictly increasing subsequence, fill the unused indices with the standard
representatives. The same reference-word limit then applies.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ B : ℝ}
    {z : Spacing → Spacing} {D : Calibration} {G : ScalarStressKernel 2 (Fin 2)}
    {n : ℕ} {x : ℕ → Fin n → Site} {y : Config 2 n} {a : ℕ → Spacing}

theorem ReferenceValue.reindex (h : ReferenceValue ν Δ B z D G)
    (l : Fin n → Fin 2 ⊕ Tensor) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hy : Function.Injective y)
    (hx : Tendsto (fun k => position (integerMesh (m k)) ∘ x k) atTop (𝓝 y)) :
    Tendsto (fun k => word ν Δ B z D (integerMesh (m k)) (m k)
      (referenceSlot ∘ l) (x k)) atTop (𝓝 (G n l y)) := by
  refine tendsto_of_subseq_tendsto fun φ hφ => ?_
  obtain ⟨ψ, hψ, hm'⟩ := strictMono_subseq_of_tendsto_atTop (hm.comp hφ)
  let ρ := m ∘ φ ∘ ψ
  have hρ : StrictMono ρ := hm'
  let X := Function.extend ρ (x ∘ φ ∘ ψ) (fun k => meshSite k ∘ y)
  have hex (j : ℕ) : X (ρ j) = x (φ (ψ j)) := hρ.injective.extend_apply _ _ _
  have hX : Tendsto (fun k => position (integerMesh k) ∘ X k) atTop (𝓝 y) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (Metric.tendsto_nhds.mp (hx.comp (hφ.comp hψ.tendsto_atTop)) ε hε)
    filter_upwards [eventually_ge_atTop (ρ N), Metric.tendsto_nhds.mp (tendsto_meshConfig y)
      ε hε] with k hk hg
    by_cases hk' : ∃ j, ρ j = k
    · obtain ⟨j, rfl⟩ := hk'
      rw [hex]
      exact hN j (hρ.le_iff_le.mp hk)
    · rw [show X k = meshSite k ∘ y from Function.extend_apply' _ _ k hk']
      exact hg
  refine ⟨ψ, ((h n l X y hy hX).comp hρ.tendsto_atTop).congr ?_⟩
  intro j
  rw [Function.comp_apply, hex]
  rfl

/-- Index for the reciprocal mesh with the same resolution, once the
rounded inverse spacing is positive. -/
def reciprocalIndex (a : Spacing) : ℕ := resolution a - 1

theorem tendsto_reciprocalIndex (ha : Vanishing a) :
    Tendsto (reciprocalIndex ∘ a) atTop atTop := by
  refine tendsto_atTop.mpr fun r => ?_
  filter_upwards [(tendsto_resolution ha).eventually (eventually_ge_atTop (r + 1))] with k hk
  simp only [reciprocalIndex, Function.comp_apply]
  omega

theorem reciprocal_resolution (ha : Vanishing a) :
    ∀ᶠ k in atTop, resolution (integerMesh (reciprocalIndex (a k))) = resolution (a k) := by
  filter_upwards [(tendsto_resolution ha).eventually (eventually_gt_atTop 0)] with k hk
  rw [integerMesh, resolution_inverseWidth, Nat.succPNat_coe, reciprocalIndex]
  omega

theorem tendsto_reciprocal_ratio (ha : Vanishing a) :
    Tendsto (fun k => (a k).val / (integerMesh (reciprocalIndex (a k))).val) atTop (𝓝 1) := by
  refine (tendsto_resolution_product ha).congr' ?_
  filter_upwards [reciprocal_resolution ha] with k hk
  rw [← hk, integerMesh, resolution_inverseWidth, inverseWidth, div_inv_eq_mul]

theorem tendsto_reciprocal_centers (ha : Vanishing a)
    (hx : Tendsto (fun k => position (a k) ∘ x k) atTop (𝓝 y)) :
    Tendsto (fun k => position (integerMesh (reciprocalIndex (a k))) ∘ x k)
      atTop (𝓝 y) := by
  have h := (tendsto_reciprocal_ratio ha).inv₀ one_ne_zero
  rw [inv_one] at h
  refine tendsto_pi_nhds.mpr fun i => ?_
  have ht := h.smul (tendsto_pi_nhds.mp hx i)
  rw [one_smul] at ht
  exact ht.congr fun k => by
    rw [inv_div]
    exact (Magnetic.position_change _ _ _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
