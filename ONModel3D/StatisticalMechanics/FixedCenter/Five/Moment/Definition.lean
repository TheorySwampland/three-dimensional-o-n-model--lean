module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Split.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Projection

/-! The four-axis data and their unnormalized weight in `centerstep/slope.md`.
The total squared radius is positive almost surely at every site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment

open MeasureTheory LeeYang PhaseDiagram
open Moderate.Coupling (Distinct both outer both_nonneg both_le_one)
open QuantumFieldTheory.SpinField.Critical

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] {a b c d : Fin N}

/-- Squared radius in the two planes, before the split. -/
def total (a b c d : Fin N) (η : V → Spin N) (i : V) := both a b c d (η i)

/-- The exchange action of the coordinates outside both planes. -/
def exterior (a b c d : Fin N) (u v : E → V) (J : E → ℝ) (η : V → Spin N) :=
  ∑ e, J e * outer a b c d (η (u e)) (η (v e))

/-- Unnormalized weight of the external data, including both angular integrals. -/
def weight (a b c d : Fin N) (u v : E → V) (J s : E → ℝ) (η : V → Spin N) :=
  Real.exp (exterior a b c d u v J η) *
    Split.mass (total a b c d η) (Split.plus u v J s (total a b c d η))

theorem ae_both_pos (h : Distinct a b c d) : ∀ᵐ x ∂sphereLaw N, 0 < both a b c d x := by
  filter_upwards [Charge.ae_coord_ne_zero h.ab] with x hx
  rw [← Moderate.Coupling.total_eq, Moderate.Coupling.total]
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)) (sq_nonneg _)

omit [Fintype V] in
theorem total_mem (h : Distinct a b c d) (η : V → Spin N) :
    total a b c d η ∈ Set.Icc 0 1 :=
  ⟨fun _ => both_nonneg _, fun _ => both_le_one h _⟩

theorem ae_box (h : Distinct a b c d) : ∀ᵐ η ∂prior V N, Split.Box (total a b c d η) := by
  have he (i : V) : ∀ᵐ η ∂prior V N, 0 < both a b c d (η i) :=
    (measurePreserving_eval (fun _ : V => sphereLaw N) i).quasiMeasurePreserving.ae (ae_both_pos h)
  exact (ae_all_iff.mpr he).mono fun η hη => ⟨hη, (total_mem h η).2⟩

omit [Fintype V] in
theorem continuous_total (a b c d : Fin N) : Continuous (total (V := V) a b c d) :=
  continuous_pi fun i => by
    simp only [total, ← Moderate.Coupling.total_eq]
    exact Moderate.Coupling.continuous_total.comp (continuous_subtypeVal.comp (continuous_apply i))

omit [Fintype V] in
theorem continuous_exterior (a b c d : Fin N) (u v : E → V) (J : E → ℝ) :
    Continuous (exterior a b c d u v J) := by
  unfold exterior outer Charge.planar
  fun_prop

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment
end
