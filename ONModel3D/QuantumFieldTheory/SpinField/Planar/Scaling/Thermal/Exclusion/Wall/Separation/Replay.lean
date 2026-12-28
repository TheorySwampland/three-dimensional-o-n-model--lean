module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Translate

/-! Select a single retained angle label for every translation.
Its construction uses only the zero-charge two-copy magnetic limit.
Every other charge then transfers by the retained vacuum marginal. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι Γ I : Type*} [AddCommGroup Γ] [Countable Γ] [MeasurableSpace Γ]
  [MeasurableSingletonClass Γ] {l : Filter ι} {j : ι → ℕ} {t : ℝ} {B D : ι → Set Site}
  {h : Realizes ν S p u Q} {g : I → Annulus t} {b : (I → ℝ) → Γ} {L : ι → Spin → Γ}
variable {G : ι → Set Site} {μ : ι → Measure Spin} {k : Γ}
  {M : ProbabilityMeasure ((I → ℝ) × (I → ℝ))}
variable {V : ι → Γ → ProbabilityMeasure Spin} {w : ProbabilityMeasure Γ}
  {E J : ι → Set Site}

def Replay (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ)
    (g : I → Annulus t) (G : ι → Set Site) (V : ι → Γ → ProbabilityMeasure Spin)
    (b : (I → ℝ) → Γ) : Prop :=
  ∀ k, ∃ M, Couples h l j g G (fun i => (V i k).toMeasure) M ∧
    ∀ᵐ z ∂M.toMeasure, b z.1 - b z.2 = k

theorem Replay.labels (hr : Replay h l j g G V b)
    (hb : Measurable b) (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hj : Tendsto j l atTop) (h₀ : ∀ i, (V i 0).toMeasure = vacuum)
    (he : ∀ i, G i ⊆ E i) (hw : ∀ k, 0 < w.toMeasure.real {k})
    (hu : Dominates l E (fun i => replaced (G i) (J i)) (fun i => mix w (V i))) :
    ∃ a : ι → Spin → Γ, (∀ i, Measurable (a i)) ∧ (∀ i, DependsOn (a i) (G i)) ∧
      ∀ k, ∃ M, Registers h l j g (fun i => V i k) a k M b := by
  obtain ⟨M,hm,hz⟩ := hr 0
  simp only [h₀] at hm
  have ha := hm.access hS hb (hz.mono fun _ h => sub_eq_zero.mp h)
  obtain ⟨a,hd,ht⟩ := ha.table hb hν hS hj
  refine ⟨a,ht.observed,hd,fun k => ?_⟩
  obtain ⟨Q,h₁,h₂⟩ := hr k
  have hv := hu.trans (mix_member V (hw k))
  have hs : Dominates l G (fun _ => vacuum) (fun i => (V i k).toMeasure) :=
    hv.marginal (.of_forall fun i => ⟨he i,.inl Set.Subset.rfl⟩)
  exact ⟨_,h₁.registers h₂ ht hd hs hν hS hj⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
