module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Generator
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Symmetry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Radial.Bump
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Multiplier

/-! The unit-mass windows read each separated real word. For a conjugate
pair the original full-spin unit gives the canonical component power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Even

open Critical Critical.Interaction Collision Filter QFTInfra.Foundation
open Collision.Split (bump bump_at)
open FirstZero.Ball (RealWord word_limit)
open scoped Topology

variable {S : LatticeFamily} {Q : FieldLaw 2} {Δ : ℝ}

/-- The shrinking nonnegative unit-mass window at a separated point. -/
def ball (x : Point 2) (k : ℕ) : FirstZero.Label :=
  ⟨bump x k,(bump_at x k).hasCompactSupport,(bump_at x k).nonneg⟩

theorem label_limit (hS : IsRawField S) (hQ : Q ∈ family S) (hs : Scales Q Δ)
    {n : ℕ} (l : Fin n → Fin 2) {x : Config 2 n} (hi : Function.Injective x) :
    Tendsto (fun k => RealWord Q l (fun i => (ball (x i) k).val)) atTop
      (𝓝 (((Real.sqrt 2)^n)⁻¹ * componentKernel Q n l x)) := by
  obtain ⟨b,a,z,h⟩ := hQ
  obtain ⟨M,W,hm,hK,_,_,_⟩ := h.canonical hS hs
  have ht := word_limit hm.1 hK l hi (F := fun k i => (ball (x i) k).val)
    Rotation.radius_tendsto (fun k i => bump_at (x i) k)
  refine (ht.const_mul (((Real.sqrt 2)^n)⁻¹)).congr fun k => ?_
  simp only [RealWord, mixedMoment_map_smul, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ (Real.sqrt_pos.mpr zero_lt_two).ne'), one_mul]

theorem pair_limit (hS : IsRawField S) (hQ : Q ∈ family S) (hs : Scales Q Δ)
    {x y : Point 2} (hne : x ≠ y) :
    Tendsto (fun k => (FirstZero.table Q [ball x k] [ball y k]).re) atTop
      (𝓝 (powerKernel Δ x y)) := by
  obtain ⟨b,a,z,h⟩ := hQ
  obtain ⟨M,W,hm,hK,_,_,hu⟩ := h.canonical hS hs
  let X : Config 2 2 := ![x,y]
  let l : Fin 2 → Fin 2 := ![0,0]
  have hi : Function.Injective X := Matrix.injective_pair_iff_ne.mpr hne
  have he : componentKernel Q 2 l X = powerKernel Δ x y := by
    simpa only [l, X, ite_true, powerKernel] using! hu 0 0 x y hne
  have ht := word_limit hm.1 hK l hi (F := fun k i => (ball (X i) k).val)
    Rotation.radius_tendsto (fun k i => bump_at (X i) k)
  have ht' : Tendsto (fun k => RealWord (Q.map fun ω => Real.sqrt 2 • ω) l
      (fun i => (ball (X i) k).val)) atTop (𝓝 (powerKernel Δ x y)) := he ▸ ht
  refine ht'.congr fun k => ?_
  have hp : (FirstZero.table Q [ball x k] [ball y k]).re =
      Collision.pair Q (ball x k).val (ball y k).val := by
    simp only [FirstZero.table, List.map_cons, List.map_nil]
    rw [moment_singleton,
      magnetic_pair_of_orthogonal (h.orthogonal hS) (h.regularLaw hS).products, Complex.ofReal_re]
  rw [hp]
  rw [RealWord, mixedMoment_map_smul, Real.sq_sqrt zero_le_two]
  simp only [mixedMoment, Fin.prod_univ_two, X, l, Matrix.cons_val_zero, Matrix.cons_val_one,
    Collision.pair, windowPair]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Even
end
