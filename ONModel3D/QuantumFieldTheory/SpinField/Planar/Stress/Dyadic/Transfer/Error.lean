module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Identity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Long

/-! L¹ control of the centered finite chain.
The error is integrated over the actual prior and its own reports.
The bound permits a different envelope for each of the two tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable {I : Type} [Fintype I] {ν : Grid.Law} {T : Grid.Table I} {r : ℕ}
    {M E : ℝ} {c : Part}

theorem centered_error_le {F G : Observable}
    (hf : Integrable F ν.toMeasure) (hg : Integrable G ν.toMeasure)
    (hz : (∫ σ, G σ ∂ν.toMeasure) = 0) :
    (∫ σ, |Grid.centered ν F σ - G σ| ∂ν.toMeasure) ≤
      2 * ∫ σ, |F σ - G σ| ∂ν.toMeasure := by
  let t := ∫ σ, F σ ∂ν.toMeasure
  have ht : |t| ≤ ∫ σ, |F σ - G σ| ∂ν.toMeasure := by
    have he : t = ∫ σ, F σ - G σ ∂ν.toMeasure := by
      rw [integral_sub hf hg, hz, sub_zero]
    rw [he]
    exact abs_integral_le_integral_abs
  have hw : Integrable (fun σ => |F σ - G σ|) ν.toMeasure := (hf.sub hg).abs
  have hu : Integrable (fun σ => |Grid.centered ν F σ - G σ|) ν.toMeasure :=
    ((hf.sub (integrable_const t)).sub hg).abs
  refine (integral_mono hu (hw.add (integrable_const |t|)) ?_).trans ?_
  · intro σ
    change |F σ - t - G σ| ≤ |F σ - G σ| + |t|
    rw [sub_right_comm]
    exact abs_sub _ _
  rw [integral_add' hw (integrable_const _), integral_const, probReal_univ,
    one_smul, two_mul]
  exact add_le_add le_rfl ht

/-- Integrated upper bound on the two affine identities and the omitted
long tuples. The absolute value is taken after forming the residual. -/
def Residual (T : Grid.Table I) (ν : Grid.Law) (M : ℝ) (c : Part) (E : ℝ) : Prop :=
  ∃ g : SpinConfiguration 2 × (I × Fin 2 → ℝ) → ℝ,
    Integrable g (ν.toMeasure.prod (Grid.noise I)) ∧
    (∀ᵐ p ∂ν.toMeasure.prod (Grid.noise I), |errorAt T ν M c (Grid.report T p.1 p.2)| ≤ g p) ∧
    (∫ p, g p ∂ν.toMeasure.prod (Grid.noise I)) ≤ E

theorem Residual.bound (h : Residual T ν M c E) (hM : 1 ≤ M)
    (hS : ∀ u, IsBoundedObservable (T.signal u))
    (hV : ∀ i b j, IsBoundedObservable (T.velocity i b j))
    (hs : ∀ u, DependsOn (T.signal u) (box r : Set Site)) :
    (∫ σ, |fullRead T ν M c σ - positionRead T ν c σ| ∂ν.toMeasure) ≤ E := by
  obtain ⟨g, hg, hle, hE⟩ := h
  rw [integral_prod _ hg] at hE
  refine le_trans (integral_mono_ae ((fullRead_integrable ν c hM hS hV hs).sub
    (positionRead_zero ν c hS hV).1).abs hg.integral_prod_left ?_) hE
  filter_upwards [fullRead_identity ν c hM hS hV hs, hg.prod_right_ae,
    Measure.ae_ae_of_ae_prod hle] with σ he hi hb
  change |(fullRead T ν M c - positionRead T ν c) σ| ≤ _
  rw [he, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le hi (hb.mono fun _ hl => (Real.norm_eq_abs _).trans_le hl)

theorem Residual.centered (h : Residual T ν M c E) (hM : 1 ≤ M)
    (hS : ∀ u, IsBoundedObservable (T.signal u))
    (hV : ∀ i b j, IsBoundedObservable (T.velocity i b j))
    (hs : ∀ u, DependsOn (T.signal u) (box r : Set Site)) :
    (∫ σ, |Grid.centered ν (fullRead T ν M c) σ - positionRead T ν c σ| ∂ν.toMeasure) ≤
      2 * E := by
  obtain ⟨hi, hz⟩ := positionRead_zero ν c hS hV
  exact (centered_error_le (fullRead_integrable ν c hM hS hV hs) hi hz).trans
    (mul_le_mul_of_nonneg_left (h.bound hM hS hV hs) zero_le_two)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
