module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Axis.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge.Pair
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Multiplying a mark by its inverse reference acts on both the source and its projected reading. The same scalar multiplies the two-copy area in each copy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Axis

open Finset Real TreeJet WordJet PowerSeries
open Expense (Colored Commutes Invariant Same)
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped Classical

variable {Ω I J : Type} [Fintype Ω] [Fintype I] [Fintype J]
    {Q : Model Ω} {P : Kernel Ω I} {T : Kernel Ω J}
    {f : Fin 2 → I → Direction} {g : Fin 2 → J → Direction}
    {a : Group3 → Equiv.Perm Ω} {e : Group3 → Equiv.Perm I} {d : Group3 → Equiv.Perm J}
    {k : ℕ} {r : ℝ}

variable {u : I → Direction} {v : J → Direction} {x y : Direction}
    {M N η : ℝ}

def scaled (u : I → Direction) (x : Direction) := fun z => u z * x

omit [Fintype I] in
theorem scale_colors (hf : Colored e k f) (x : Direction) :
    Colored e k (fun i => scaled (f i) x) := by
  intro a ha i z
  unfold scaled
  rw [← mul_assoc]
  exact (hf a ha i z).mul (fun _ _ => rfl)

omit [Fintype I] in
theorem bound (hu : ∀ i, testNorm k r (u i) ≤ M)
    (hx : testNorm k r x * M ≤ N) (i : I) :
    testNorm k r (scaled u x i) ≤ N := by
  rw [scaled,mul_comm]
  exact (map_mul_le_mul ..).trans ((mul_le_mul_of_nonneg_left (hu i) (apply_nonneg ..)).trans hx)

omit [Fintype Ω] in
theorem report_scaled (P : Kernel Ω I) (u : I → Direction) (x : Direction) (w : Ω) :
    report P (scaled u x) w = report P u w * x := by
  simp only [report,scaled,sum_mul,mul_assoc]

theorem pair_left (Q : Model Ω) (P : Kernel Ω I) (T : Kernel Ω J)
    (u : I → Direction) (v : J → Direction) (x : Direction) :
    paired Q P T (scaled u x) v = paired Q P T u v * x := by
  rw [paired,paired,← Q.law_mul]
  refine congrArg Q.law (funext fun w => ?_)
  rw [Pi.mul_apply,Pi.mul_apply,report_scaled]
  ring

theorem pair_scale (Q : Model Ω) (P : Kernel Ω I) (T : Kernel Ω J)
    (u : I → Direction) (v : J → Direction) (x y : Direction) :
    paired Q P T (scaled u x) (scaled v y) = paired Q P T u v * (x*y) := by
  rw [pair_left,paired_symm Q P T u, pair_left,paired_symm Q T P v]
  ring

theorem own (h : Wedge.Matches Q T k r v (source Q P u T) η) (x : Direction) :
    Wedge.Matches Q T k r (scaled v x) (source Q P (scaled u x) T) (η * testNorm k r x) := by
  intro a ha
  have ht : Q.law (report T (scaled v x*a)) = Q.law (report T (v*a))*x := by
    rw [← Q.law_mul]
    refine congrArg Q.law (funext fun w => ?_)
    simp only [report,scaled,Pi.mul_apply,sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  change testNorm k r (paired Q P T (scaled u x) a - _) ≤ _
  rw [pair_left,ht,← sub_mul]
  exact (map_mul_le_mul ..).trans (mul_le_mul_of_nonneg_right (h a ha) (apply_nonneg ..))

open WordJet.Refine (wedge)

theorem area (Q : Model Ω) (P : Kernel Ω I) (k : ℕ) (r : ℝ)
    (u v : I → Direction) (x y : Direction) :
    Wedge.area Q P k r (scaled u x) (scaled v y) ≤
      testNorm k r x * testNorm k r y * Wedge.area Q P k r u v := by
  rw [Wedge.area,Wedge.area,← Wedge.both_scale]
  refine Wedge.both_mono (Q.charge_nonneg P) fun i j => ?_
  rw [show wedge (scaled u x) (scaled v y) i j = x*y*wedge u v i j by
    simp only [wedge,scaled]; ring]
  exact (map_mul_le_mul ..).trans (mul_le_mul_of_nonneg_right
    (map_mul_le_mul ..) (apply_nonneg ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Axis
end
