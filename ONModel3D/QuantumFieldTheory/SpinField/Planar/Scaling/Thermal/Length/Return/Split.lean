module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Travel.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Travel.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Radial.Bump
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Unique
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Smoothing

/-! The reference bumps define one repeated limit at each pair of
centers. All comparisons are within the chosen field law, so the
limit may still depend on the separation of the two centers. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Critical Collision Filter QFTInfra.Foundation
open FirstZero.Return (Tail)
open scoped Topology

variable {ν : Path} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {U : Tail} {x y : Point 2}

theorem Snapshot.repeated_bounded (h : Snapshot ν S z μ U) (hxy : x ≠ y)
    {f g : ℕ → RealTest} (hf : Concentrates f x) (hg : Concentrates g y) (k : ℕ) :
    IsBoundedUnder (· ≤ ·) atTop (fun j => repeated μ k (f j) (g j)) ∧
    IsBoundedUnder (· ≥ ·) atTop (fun j => repeated μ k (f j) (g j)) := by
  have hi : Function.Injective (Sum.elim (fun _ : Fin 1 => x) (fun _ : Fin 1 => y)) := by
    rintro (i|i) (j|j) he
    · exact congrArg Sum.inl (Subsingleton.elim i j)
    · exact (hxy he).elim
    · exact (hxy he.symm).elim
    · exact congrArg Sum.inr (Subsingleton.elim i j)
  have hp := tendsto_moment_of_concentrates_on h hi (f := fun _ => f) (g := fun _ => g)
    (fun _ => hf) (fun _ => hg)
  simp only [List.ofFn_const, List.replicate_succ, List.replicate_zero] at hp
  have ht := (Complex.continuous_re.tendsto _).comp hp
  refine ⟨((ht.pow k).const_mul (k.factorial : ℝ)).isBoundedUnder_le.mono_le ?_,
    isBoundedUnder_of_eventually_ge (a := 0) ?_⟩
  · exact Eventually.of_forall fun j => h.repeated_le (hf.window j) (hg.window j) k
  · exact Eventually.of_forall fun j => h.repeated_nonneg (hf.window j) (hg.window j) k

theorem Snapshot.unique (h : Snapshot ν S z μ U) : Split.Unique μ := by
  intro k x y hxy
  have hx := Split.bump_concentrates x
  have hy := Split.bump_concentrates y
  have href := h.repeated_bounded hxy hx hy k
  refine ⟨limsup (fun j => repeated μ k (Split.bump x j) (Split.bump y j)) atTop,?_⟩
  intro f g hf hg
  have hb := h.repeated_bounded hxy hf hg k
  have h₁ := Split.compare_limit h.regular.products h.translation Split.smoothing
    h.comparison k hxy hx hy hf hg href.2 hb.1
  have h₂ := Split.compare_limit h.regular.products h.translation Split.smoothing
    h.comparison k hxy hf hg hx hy hb.2 href.1
  exact tendsto_of_le_liminf_of_limsup_le h₁
    (h₂.trans (liminf_le_limsup href.1 href.2)) hb.1 hb.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
