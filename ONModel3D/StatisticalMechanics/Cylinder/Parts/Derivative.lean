module

public import ONModel3D.StatisticalMechanics.Cylinder.Parts.Flip
public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Second
public import ONModel3D.StatisticalMechanics.Cylinder.Blocks.Rotation
import Mathlib.Tactic

/-! Differentiate the extensive squared mean and its conditional
prediction. In differentiating the load we use the sign mean times
the rotation of the prediction, so no inverse hidden amplitude occurs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Parts

open Conditional
open Sign (axis action)
open FixedCenter.Large.Sign (flip flip_hidden flip_other)
open LayerBridge.Capacity (Changes)

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {N : ℕ+} {c : Fin N}

omit [AddCommGroup T] [DecidableEq T] in
private theorem component (σ : T → Spin N) (a : Fin N) :
    PhaseDiagram.torusMean σ a = (Fintype.card T : ℝ)⁻¹ * along a σ := by
  have he : (∑ i, (σ i).val) a = along a σ :=
    map_sum (EuclideanSpace.proj (𝕜 := ℝ) a) (fun i => (σ i).val) _
  rw [PhaseDiagram.torusMean,PiLp.smul_apply,smul_eq_mul,he]

omit [AddCommGroup T] [DecidableEq T] in
theorem mark_flip (hc : c ≠ 0) (i : T) (σ : T → Spin N) (ε : T → ℤˣ) :
    bit i ε * Blocks.mark c i (flip 0 ε σ) = drift c i σ ε := by
  rw [Blocks.mark,component,component,along_flip,along_other hc,flip_other _ _ _ hc,
    flip_hidden,drift]
  change bit i ε * (2 * (bit i ε * axis σ i * _ - _)) = _
  rw [mul_left_comm, mul_sub, ← mul_assoc, ← mul_assoc,
    ← mul_assoc (bit i ε) (bit i ε), ← sq,bit_sq]
  ring

theorem moves_sample (hc : c ≠ 0) (i : T) : Moves c i sample (drift c i) := by
  have hx := moves_flip hc (Blocks.changes_extensive c i)
  simp only [mark_flip hc] at hx
  exact hx

variable (β : ℝ) (p : Site →+ T) (h : ℝ)

theorem changes_F (hc : c ≠ 0) (i : T) :
    Changes 0 c (Pi.single i 1) (F β p h) (fun σ => axis σ i * f β p h c σ i) := by
  have he := (moves_sample hc i).mean hc β p h
  have heq := funext fun σ : T → Spin N => F_mean β p h σ
  simp_rw [heq,← derivative_eq]
  exact he

omit [AddCommGroup T] in
theorem moves_drift (hc : c ≠ 0) (i j : T) : Moves c i (drift c j) (dDrift c i j) := by
  intro ε t σ
  have hx := (changes_axis hc i j t σ).mul (changes_along hc i t σ)
  have hy := (changes_coord hc i j t σ).mul ((changes_total hc i ε t σ).const_mul (bit j ε))
  exact ((hx.sub hy).const_mul 2).div_const (Fintype.card T : ℝ)

theorem moves_score (hc : c ≠ 0) (i j : T) :
    Moves c i (score β p h c j) (dScore β p h c i j) := by
  intro ε t σ
  exact (changes_coord hc i j t σ).neg.mul
    ((changes_source hc β p h i j ε t σ).const_mul (bit j ε))

theorem changes_derivative (hc : c ≠ 0) (i j : T) :
    Changes 0 c (Pi.single i 1) (fun σ => derivative β p h c σ j)
      (fun σ => second β p h c σ i j) := by
  intro t σ
  exact ((moves_drift hc i j).mean hc β p h t σ).add
    ((moves_sample hc i).cov (moves_score β p h hc i j) hc β p h t σ)

theorem changes_bit (hc : c ≠ 0) (i j : T) :
    Changes 0 c (Pi.single i 1) (fun σ => mean (action β p h) σ (bit j))
      (fun σ => cov (action β p h) σ (bit j) (score β p h c i σ)) := by
  have hx : Moves c i (fun _ => bit j) (fun _ _ => 0) :=
    fun ε t _ => hasDerivAt_const t _
  simpa only [mean_const,zero_add] using hx.mean hc β p h

theorem changes_load (hc : c ≠ 0) (i j : T) :
    Changes 0 c (Pi.single i 1) (fun σ => Blocks.load β p h (f β p h c) σ j)
      (fun σ => D β p h c σ i j) := by
  simp_rw [load_eq]
  intro t σ
  exact (changes_bit β p h hc i j t σ).mul (changes_derivative β p h hc i j t σ)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Parts
end
