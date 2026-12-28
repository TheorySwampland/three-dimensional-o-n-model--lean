module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Finite.Atom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Exponential.Clip
import NonzeroQFT.MomentBound

/-! Compactness controls every fixed mesh. An eventual fourth
exponential moment estimate also bounds the limit, by applying the
second moment theorem to the exponential of twice the absolute value. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union.Exponential

open Critical Filter MeasureTheory Scaling
open Strong.Mesh (field)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}

theorem lattice (hS : IsRawField S) (ν : ProbabilityMeasure Ω)
    (z : Spacing → Spacing) (t : Spacing) (f : SpinTest 2) :
    MemLp (fun σ => Real.exp (field S z t σ f)) 2 ν.toMeasure := by
  have h : Continuous (fun σ => Real.exp (field S z t σ f)) :=
    ((continuous_eval_const f).comp ((lattice_scaled hS z).continuous t)).rexp
  exact (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mpr
    ((h.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))

theorem limit (hS : IsRawField S) (h : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (f : SpinTest 2) {C : ℝ} (hc : ∀ᶠ n in atTop,
      (∫ σ, Real.exp (4 * |field S z (a n) σ f|) ∂ν.toMeasure) ≤ C) :
    Integrable (fun ω : Field 2 => Real.exp (4 * |ω f|)) μ.toMeasure ∧
      (∫ ω, Real.exp (4 * |ω f|) ∂μ.toMeasure) ≤ C := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hc
  have ht : Continuous (fun ω : Field 2 => Real.exp (2 * |ω f|)) :=
    (continuous_const.mul (continuous_eval_const f).abs).rexp
  have hu := NonzeroQFT.integrable_sq_and_integral_le_of_tendsto
    (h.comp (tendsto_add_atTop_nat N)) ht
    (fun j => (lattice_scaled hS z).integrable ν (a (j+N)) (ht.pow 2)) (C := C)
  simp only [Function.comp_apply,fourth] at hu
  apply hu
  intro j
  have hm : Continuous (fun ω : Field 2 => Real.exp (4 * |ω f|)) :=
    (continuous_const.mul (continuous_eval_const f).abs).rexp
  exact (integral_map (lattice_scaled hS z (a (j+N))).1.aemeasurable
    hm.aestronglyMeasurable).trans_le (hN _ (Nat.le_add_left N j))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union.Exponential
