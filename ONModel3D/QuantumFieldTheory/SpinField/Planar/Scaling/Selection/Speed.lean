module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Definition.Lattice
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Order.Filter.AtTopBot.Floor

/-! Place every positive spacing sequence on one logarithmic mesh.
The index of the preceding point is common to all the observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed

open Critical Filter Set
open scoped Topology

/-- Spacing at real logarithmic time. -/
def spacing (s : ℝ) : Spacing := ⟨Real.exp (-s), Real.exp_pos _⟩

/-- The logarithmic mesh in lattice spacing coordinates. -/
def mesh (s₀ ℓ : ℝ) : ℕ → Spacing := spacing ∘ time s₀ ℓ

theorem spacing_neg_log (a : Spacing) : spacing (-Real.log a.val) = a := by
  apply Subtype.ext
  exact (congrArg Real.exp (neg_neg _)).trans (Real.exp_log a.property)

variable {ℓ β : ℝ} {H : ℝ → ℝ}

theorem vanishing_mesh (s₀ : ℝ) (hℓ : 0 < ℓ) : Vanishing (mesh s₀ ℓ) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_time s₀ hℓ)

theorem tendsto_neg_log {d : ℕ → Spacing} (hd : Vanishing d) :
    Tendsto (fun j => -Real.log (d j).val) atTop atTop := by
  have ht : Tendsto (fun j => (d j).val) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hd, Eventually.of_forall fun j => (d j).property⟩
  exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp ht)

/-- Floor the real logarithmic times only after subtracting the initial
time and dividing by the step. No mesh point is required before the origin. -/
theorem exists_preceding (s₀ : ℝ) (hℓ : 0 < ℓ) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) :
    ∃ b : ℕ → ℕ, Tendsto b atTop atTop ∧
      ∀ᶠ j in atTop, t j ∈ Icc (time s₀ ℓ (b j)) (time s₀ ℓ (b j) + ℓ) := by
  have hsub : Tendsto (fun j => t j - s₀) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-s₀) ht
  refine ⟨fun j => ⌊(t j - s₀) / ℓ⌋₊,
    tendsto_nat_floor_atTop.comp (hsub.atTop_div_const hℓ), ?_⟩
  filter_upwards [ht.eventually_ge_atTop s₀] with j hj
  have hl := (le_div_iff₀' hℓ).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hj) hℓ.le))
  have hu := (div_lt_iff₀' hℓ).mp (Nat.lt_floor_add_one ((t j - s₀) / ℓ))
  refine ⟨le_sub_iff_add_le'.mp hl, ?_⟩
  simpa only [time, mul_add, mul_one, add_assoc] using (sub_lt_iff_lt_add'.mp hu).le

variable {ι : Type*} {observe : ι → Spacing → ℝ}

/-- Complete mesh steps have the cost required by the first exit argument. -/
theorem speed (s₀ : ℝ) (hℓ : 0 < ℓ) (hβ : 0 < β) (h : Envelope H ℓ)
    (hobs : ∀ i, Bound H β (observe i ∘ spacing)) :
    ∀ i, ∃ K : ℝ, ∀ᶠ n in atTop,
      |observe i (mesh s₀ ℓ (n + 1)) - observe i (mesh s₀ ℓ n)| ≤ K * cost H β s₀ ℓ n :=
  fun i => (hobs i).step s₀ hℓ hβ h

/-- All observations agree asymptotically with their values at the
preceding mesh point, for any vanishing sequence of positive spacings. -/
theorem shift (s₀ : ℝ) (hℓ : 0 < ℓ) (hβ : 0 < β) (h : Envelope H ℓ)
    (hobs : ∀ i, Bound H β (observe i ∘ spacing)) :
    ∀ d : ℕ → Spacing, Vanishing d →
      ∃ b : ℕ → ℕ, Tendsto b atTop atTop ∧ ∀ i,
        Tendsto (fun j => observe i (d j) - observe i (mesh s₀ ℓ (b j))) atTop (𝓝 0) := by
  intro d hd
  obtain ⟨b, hb, hw⟩ := exists_preceding s₀ hℓ (tendsto_neg_log hd)
  refine ⟨b, hb, fun i => ?_⟩
  simpa only [mesh, Function.comp_apply, spacing_neg_log] using
    (hobs i).tendsto_sub hℓ hβ h hb hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed
