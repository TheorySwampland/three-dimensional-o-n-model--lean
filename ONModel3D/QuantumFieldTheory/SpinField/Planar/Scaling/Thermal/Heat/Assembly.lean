module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Dipole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Terminal

/-! Same-temperature assembly for `xy-cft/uniqueness.md` (4).
Fix a single thermodynamic state, realization and dose. The magnetic
smearing is in the law used for the infrared lower bound. Every thermal
mark uses the actual thermal unit of this state along this realization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

open Filter MeasureTheory
open Infrared (Cubic Dipole covariance)

/-- The hypotheses at one fixed complexity and loss. The additional
magnetic class and the gap parameters are chosen before the radius.
The signed two-copy test and the derivative stencil share the same linear
reading. This input contains no estimate on the size of that reading. -/
def FixedOrder (ν : ProbabilityMeasure (SpinConfiguration 2)) (t : ℝ) (ℓ : ℕ → ℕ)
    (F : ℕ → ℝ → Set ℝ) (i : ℕ) (δ : ℝ) : Prop :=
  ∃ (j : ℕ) (Y : ℝ → Set (Marking ν t ℓ)) (B α D K : ℝ), Marking.Uniform Y B ∧ 0 < α ∧ 1 ≤ K ∧
    ∀ᶠ S : ℝ in atTop, ∃ (X : Type) (p v : X → ℝ) (ready : X → Prop),
      F i S ⊆ Set.range v ∧ Cluster p v ready S α D K (S ^ (-(11 : ℝ))) ∧
      ∀ z, ready z → ∃ m ∈ Y S, ∃ w ∈ F j S, ∃ L,
        Nonempty (Trial m S (S ^ (min δ 1)) w L) ∧
        Nonempty (Contraction (v z) L (S ^ (min δ 1)) (S ^ (-(11 : ℝ))))

/-- Separated kernel representation, crude Wick bound and fixed-order
thermal data for a single fixed inner radius. -/
def Source (ν : ProbabilityMeasure (SpinConfiguration 2)) (t : ℝ) (ℓ : ℕ → ℕ)
    (P : FieldLaw 2) (G : ℝ → ℝ) (H A : Dipole) (r : ℝ) : Prop :=
  ∃ (F : ℕ → ℝ → Set ℝ) (M : ℝ) (i : ℕ) (L : ℝ → Cubic → Shape → ℝ),
    Smearing P G H A r L (F i) ∧ (∀ j, Bound (F j) M) ∧
    ∀ j, ∀ δ : ℝ, 0 < δ → FixedOrder ν t ℓ F j δ

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {t : ℝ} {ℓ : ℕ → ℕ}
  {P : FieldLaw 2} {G : ℝ → ℝ} {H A : Dipole} {r : ℝ}

theorem hierarchy_of_fixedOrder {M : ℝ} {F : ℕ → ℝ → Set ℝ}
    (hc : ∀ j, Bound (F j) M) (hf : ∀ j, ∀ δ : ℝ, 0 < δ → FixedOrder ν t ℓ F j δ) :
    Hierarchy F M := by
  refine Hierarchy.of_cluster hc (fun i δ hδ => ?_)
  obtain ⟨j, Y, B, α, D, K, hy, hα, hk, ht⟩ := hf i δ hδ
  refine ⟨j, _, B, α, D, K, hy.budget, hα, hk, ?_⟩
  filter_upwards [ht, eventually_ge_atTop 1] with S hs hS
  obtain ⟨X, p, v, ready, hv, hcluster, h⟩ := hs
  refine ⟨X, p, v, ready, hv, hcluster, fun z hz => ?_⟩
  obtain ⟨m, hm, w, hw, L, ⟨d⟩, ⟨c⟩⟩ := h z hz
  exact ⟨m.value, ⟨m, hm, rfl⟩, w, hw, c.transfer d hS⟩

/-- Input to the thermal mass argument at one given positive radius. -/
theorem control_of_source (hG : Relative G) (hA : Separated A) (hr : 0 < r)
    (h : Source ν t ℓ P G H A r) : Control (covariance P G H A r) := by
  obtain ⟨F, M, i, L, hs, hc, hf⟩ := h
  exact control_of_smearing hG hA hr (hierarchy_of_fixedOrder hc hf) hs

/-- The covariance upper estimate on any fixed dyadic progression. -/
theorem Source.dyadic (h : Source ν t ℓ P G H A r)
    (hG : Relative G) (hA : Separated A) (hr : 0 < r) {R : ℝ} (hR : 0 < R) :
    ∃ C > (0 : ℝ), ∀ᶠ j : ℕ in atTop,
      covariance P G H A r ((2 : ℝ)^j * R) ≤ C * ((2 : ℝ)^j * R) ^ (-(47 : ℝ)/16) :=
  dyadic_upper hr hR (control_of_source hG hA hr h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
