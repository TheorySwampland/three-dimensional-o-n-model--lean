module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Forest.Integral

/-! The critical forest estimate with a fixed list of magnetic sites.
Only the thermal positions are integrated. Both kinds of labels
participate in the neighbour radii and in the forests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest

open Filter MeasureTheory
open StatisticalMechanics.PhaseDiagram (LatticeBond)
open Thermal.Dose.Forest
open scoped Topology

variable {I : Type} [Fintype I] [DecidableEq I] {n p M R K : ℕ} {a C d : ℝ}
    {x : I → LatticeBond} {y : Fin p → LatticeBond} {b : ℝ}

/-- A pointwise bound before summing any of the positions. -/
def Envelope (R K : ℕ) (a C : ℝ) (x : I → LatticeBond) (b : ℝ) : Prop :=
  ∃ r : I → ℝ, Radius R K x r ∧
    |b| ≤ C ^ Fintype.card I * ∑ s ∈ roots I K, ∑ q ∈ parents s,
      Thermal.Dose.Forest.weight R a s q x r

theorem Envelope.zero (R K : ℕ) (a : ℝ) (hC : 0 ≤ C) (x : I → LatticeBond) :
    Envelope R K a C x 0 := by
  refine ⟨fun _ => R + 1,fun _ => ⟨by positivity,fun h => ?_⟩,?_⟩
  · exact (h.not_ge (le_add_of_nonneg_right zero_le_one)).elim
  rw [abs_zero]
  exact mul_nonneg (pow_nonneg hC _) (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

theorem Envelope.scale {C' b' : ℝ} (h : Envelope R K a C x b)
    (hb : |b'| ≤ C' ^ Fintype.card I * |b|) (hc : 0 ≤ C') :
    Envelope R K a (C' * C) x b' := by
  obtain ⟨r,hr,he⟩ := h
  refine ⟨r,hr,hb.trans ?_⟩
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left he (pow_nonneg hc _)

/-- Uniform physical spacing is required only among the fixed points. -/
def Spaced (R : ℕ) (d : ℝ) (y : Fin p → LatticeBond) : Prop :=
  (∀ i, (y i).1 ∈ box R) ∧
  ∀ i j, i ≠ j → d * R ≤ ‖(y i).1 - (y j).1‖

def Pinned (M R K : ℕ) (a C : ℝ) (y : Fin p → LatticeBond)
    (U : (Fin n → LatticeBond) → ℝ) : Prop :=
  ∀ x ∈ positions (Fin n) M R, Envelope R K a C (Sum.elim x y) (U x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest
end
