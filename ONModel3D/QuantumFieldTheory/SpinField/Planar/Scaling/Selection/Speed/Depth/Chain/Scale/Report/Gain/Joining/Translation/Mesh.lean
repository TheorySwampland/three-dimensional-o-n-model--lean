module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Motion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! At reciprocal meshes the prediction estimate uses the same integer radii in physical units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation

open MeasureTheory Filter Critical NonGaussian Stress.Fixed
open Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing (jump continuous_jump)
open Recovery.Smooth.Exterior
open scoped BoundedContinuousFunction
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {n b r L : ℕ} {a : Site}

private theorem core_sample (hS : IsRawField S) (z : Spacing → Spacing) (hn : 0 < n)
    {F : Field 2 → ℝ} (hf : Measurable[information (core r)] F) :
    DependsOn (F ∘ liftField S z (reciprocal n hn)) (box (r*n) : Set Site) := by
  have h := (local_lattice hS z _ hf).mono (core_box (reciprocal n hn) r)
  simpa only [Function.comp_def,liftField,reciprocal,div_inv_eq_mul,← Nat.cast_mul,Nat.floor_natCast] using h

private theorem outside_sample (hS : IsRawField S) (z : Spacing → Spacing) (hn : 0 < n)
    {G : Field 2 → ℝ} (hg : Measurable[information (outside L)] G) (hl : 0 < L) :
    DependsOn (G ∘ liftField S z (reciprocal n hn)) (box (L*n-1) : Set Site)ᶜ := by
  have h := (local_lattice hS z _ hg).mono (outside_box (reciprocal n hn) (Nat.cast_pos.mpr hl))
  simpa only [Function.comp_def,liftField,reciprocal,div_inv_eq_mul,← Nat.cast_mul,Nat.ceil_natCast] using h

def OnMesh (μ : FieldLaw 2) (b K : ℕ) (D : ℝ) : Prop :=
  ∀ r s L : ℕ, 1 ≤ r → 2*(K*(r+b*s)) ≤ L → ∀ a ∈ box s,
  ∀ F G : Field 2 →ᵇ ℝ, ∀ M : ℝ,
    Measurable[information (core r)] F → Measurable[information (outside L)] G →
    (∀ ω, |F ω| ≤ 1) → (∀ ω, |G ω| ≤ M) →
    |((fwdDiff a)^[b] (pairing μ F G)) 0| ≤ D * ((↑(r+b*s):ℝ)/L)^b * M

theorem mesh (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (b : ℕ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∃ D : ℝ, 0 < D ∧ ∀ S, IsRawField S → ∀ z n (hn : 0 < n),
      OnMesh (law ν S z (reciprocal n hn)) b K D := by
  obtain ⟨K,hK,D,hD,hd⟩ := jump_exterior hν ht b
  refine ⟨K,hK,D,hD,?_⟩
  intro S hS z n hn r s L hr hL a ha F G M hf hg hx hy
  let Y := liftField S z (reciprocal n hn)
  have hc : Continuous Y := (lattice_scaled hS z).continuous _
  have hl : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hu : n • a ∈ box (s*n) := mem_box_norm.mpr (norm_nsmul_le.trans
    ((mul_le_mul_of_nonneg_left (mem_box_norm.mp ha) (Nat.cast_nonneg n)).trans_eq
      (by rw [Nat.cast_mul,mul_comm])))
  have ht' : 2*(K*((r+b*s)*n)) ≤ L*n := by
    simpa only [mul_assoc] using Nat.mul_le_mul_right n hL
  have he := hd (r*n) (s*n) ((r+b*s)*n) (L*n) (Nat.mul_pos hr hn)
    (by rw [add_mul,mul_assoc]) ht' _ hu (F ∘ Y) (G ∘ Y) M (F.continuous.comp hc)
    (core_sample hS z hn hf) (fun _ => hx _) (G.continuous.comp hc).measurable
    (outside_sample hS z hn hg hl) (fun _ => hy _)
  have heq : pairing (law ν S z (reciprocal n hn)) F G =
      fun x => ∫ σ, F (Y (StatisticalMechanics.shift (n • x) σ)) * G (Y σ) ∂ν.toMeasure :=
    funext (sample_pairing ν hS z hn F.continuous.measurable G.continuous.measurable)
  rw [heq]
  have hzero (σ : SpinConfiguration 2) : StatisticalMechanics.shift 0 σ = σ := by
    funext i
    simp [StatisticalMechanics.shift]
  have hh := lattice_difference ν (F.continuous.comp hc) (G.continuous.comp hc) n b a 0
  simp only [smul_zero,hzero,Function.comp_apply] at hh
  rw [hh]
  rw [Nat.cast_mul,Nat.cast_mul,mul_div_mul_right _ _ (Nat.cast_pos.mpr hn).ne'] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation
end
