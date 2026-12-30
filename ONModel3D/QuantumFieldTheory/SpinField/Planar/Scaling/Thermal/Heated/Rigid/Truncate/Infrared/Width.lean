module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Diagonal
import Mathlib.Analysis.SpecificLimits.Basic

/-! Approximate a growing physical observation by integers with vanishing relative error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram Reheat
open Infrared (zoom)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {Q P : FieldLaw 2}
    {η c C : ℝ} {G : ℝ → ℝ} {s : ℕ → ℝ}

def width (i : ℕ) : ℝ := i + 1

theorem width_pos (i : ℕ) : 0 < width i := by unfold width; positivity

theorem width_top : Tendsto width atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop

theorem choose_width (hu : ∀ i, 0 < u i) {L v R : ℕ → ℕ}
    (hR : ∀ i, R i ≤ L i * u (v i))
    (ht : Tendsto (fun i => (R i:ℝ) / u (v i)) atTop atTop) :
    ∃ a : ℕ → ℕ, Tendsto a atTop atTop ∧ (∀ i, a i ≤ L i) ∧
      Tendsto (fun i => (zoomMesh _ (width_pos (a i)) (reciprocal _ (hu (v i)))).val * (R i:ℝ))
        atTop (𝓝 1) := by
  let x i : ℝ := (R i:ℝ) / u (v i)
  let a i := ⌊x i⌋₊
  refine ⟨a,tendsto_nat_floor_atTop.comp ht,fun i => ?_,?_⟩
  · have hv : 0 < (u (v i):ℝ) := Nat.cast_pos.mpr (hu _)
    have he : x i ≤ L i := (div_le_iff₀ hv).mpr (by exact_mod_cast hR i)
    exact (Nat.floor_mono he).trans_eq (Nat.floor_natCast _)
  have hs := (tendsto_nat_floor_div_atTop.comp ht).add (tendsto_inv_atTop_zero.comp ht)
  rw [add_zero] at hs
  have h : Tendsto (fun i => width (a i)/x i) atTop (𝓝 1) := by
    refine hs.congr fun i => ?_
    rw [width,add_div,one_div]
    rfl
  have h' := h.inv₀ one_ne_zero
  rw [inv_one] at h'
  refine h'.congr fun i => ?_
  rw [inv_div]
  simp only [x,zoomMesh,Dilation.mesh,reciprocal,div_eq_mul_inv]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR
end
