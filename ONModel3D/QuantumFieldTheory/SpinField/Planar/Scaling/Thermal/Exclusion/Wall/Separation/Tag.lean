module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Classify
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Duel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Join

/-! The normalized preparations on opposite sides of a coordinate
plane have one common charge classifier. Pair masses need only stay
away from zero separately for each fixed charge. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory
open StatisticalMechanics.Stiffness.Markov (level lower upper)
open scoped Topology

variable {Γ ι : Type*} [Zero Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
  {l : Filter ι} {N : ι → ℕ} {a : ι → Fin 3} {c : ι → ℤ} {p : ι → Γ → Pair}

structure Opposite (l : Filter ι) (a : ι → Fin 3) (c : ι → ℤ) (p : ι → Γ → Pair) : Prop where
  ordinary : ∀ i, (p i 0).X = 1 ∧ (p i 0).Y = 1
  support : ∀ k, ∀ᶠ i in l, DependsOn (p i k).X (upper (a i) (c i)) ∧
    DependsOn (p i k).Y (lower (a i) (c i))
  mass : ∀ k, ∃ m : ℝ, 0 < m ∧ ∀ᶠ i in l, m ≤ ((fieldMeasure (p i k)).mass : ℝ)
  mixed : ∀ k g, g ≠ k → Tendsto
    (fun i => ∫ σ, (p i g).X σ * (p i k).Y σ ∂vacuum) l (𝓝 0)

theorem mass_positive {μ : FiniteMeasure Spin} (h : 0 < (μ.mass : ℝ)) : μ ≠ 0 := by
  refine μ.mass_ne_zero_iff.mp (fun hh => ?_)
  simp [hh] at h

theorem normalized_le {μ : FiniteMeasure Spin} {m : ℝ} (hm : 0 < m)
    (h : m ≤ (μ.mass : ℝ)) (E : Set Spin) :
    (normalizedLaw μ).toMeasure.real E ≤ m⁻¹ * μ.toMeasure.real E := by
  let : Nonempty Spin := nonempty_of_isProbabilityMeasure vacuum
  unfold normalizedLaw
  rw [μ.toMeasure_normalize_eq_of_ne_zero (mass_positive (hm.trans_le h)),
    measureReal_nnreal_smul_apply,NNReal.coe_inv]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hm h) measureReal_nonneg

namespace Opposite

omit [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ] in
theorem zero (h : Opposite l a c p) (i : ι) :
    (inserted p i 0).toMeasure = vacuum := by
  let : Nonempty Spin := nonempty_of_isProbabilityMeasure vacuum
  have he : fieldMeasure (p i 0) = (StatisticalMechanics.PhaseDiagram.XY.freeState
      NonGaussian.betaChi).toFiniteMeasure :=
    Subtype.ext (Chamber.origin (h.ordinary i).1 (h.ordinary i).2)
  rw [inserted,he,normalizedLaw]
  simp only [ProbabilityMeasure.toFiniteMeasure_normalize_eq_self]

omit [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ] in
theorem placed (h : Opposite l a c p) (k : Γ) :
    ∀ᶠ i in l, fieldMeasure (p i k) ≠ 0 ∧
      Placed (lower (a i) (c i)) (upper (a i) (c i)) (fieldMeasure (p i k)).toMeasure := by
  obtain ⟨m,hm,ht⟩ := h.mass k
  filter_upwards [ht,h.support k] with i hi hi'
  exact ⟨mass_positive (hm.trans_le hi),(Placed.pair hi'.1 hi'.2).flip⟩

theorem classify (h : Opposite l a c p) (hn : Tendsto N l atTop) :
    ∃ q : ι → Spin → Γ, (∀ i, Measurable (q i)) ∧
      (∀ i, DependsOn (q i) (lower (a i) (c i) ∩ upper (a i) (c i))) ∧
      ∀ k, Sector l (fun i => (inserted p i k).toMeasure) q k := by
  let F := fun i k => rank (level (a i) (c i)) (p i k)
  refine Patch.classify (X := F) hn (fun i k => rank_valid _ _) (fun i k => ?_) ?_
  · exact (rank_on _ _).mono (fun _ hx => ⟨le_of_eq hx,ge_of_eq hx⟩)
  intro k g hg
  obtain ⟨m,hm,ht⟩ := h.mass k
  have hu := (h.mixed k g hg).const_mul m⁻¹
  rw [mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [ht,h.support k,h.support g] with i hi hv hw
  exact (normalized_le hm hi _).trans
    (mul_le_mul_of_nonneg_left (duel_plane hv.1 hw.1 hv.2) (inv_nonneg.mpr hm.le))

end Opposite
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
