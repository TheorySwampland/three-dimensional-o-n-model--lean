module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Rescale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Pick.Total

/-! Differentiate a finite field curve at the reset signal. Use the same basis coordinates for all the physical layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent

open Finset Module
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update.Power (Form extract extract_sum)
open Perturb (line slope)
open scoped Classical

variable {X F I : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n m d : ℕ} {f : ℝ → F} {P : X → F}

open Perturb.Pick (evaluate extract_total extract_sub)

def direction (P : ℕ → X → F) (v : X) (i : ℕ) (x : X) :=
  slope (i+1) (P i) x v

variable {W : ℕ → X → F} {g : ℝ → X} {y : ℝ}

theorem Curve.sub {f' : ℝ → F} (h : Curve n f) (h' : Curve n f') :
    Curve n (fun t => f t - f' t) := by
  intro t
  change f t - f' t = _
  rw [h t,h' t,← sum_sub_distrib]
  simp only [extract_sub,smul_sub]

theorem Curve.evaluate (hg : Curve n g) (hW : ∀ i < d, Form (i+1) (W i))
    (hd : d*n ≤ m) (y : ℝ) :
    Curve m (fun t => evaluate W (g t) d y) :=
  Curve.sum (g := fun i : Fin d => fun t =>
    (y^8)^(i.val+1) • W i.val (g t)) fun i _ =>
      (hg.map (hW i.val i.isLt) ((Nat.mul_le_mul_right _ i.isLt).trans hd)).scale _

theorem extract_const_smul (m : ℕ) (c : ℝ) (f : ℝ → F) :
    extract m 1 (fun t => c • f t) = c • extract m 1 f := by
  rw [extract,extract,smul_sum]
  exact sum_congr rfl fun _ _ => smul_comm ..

variable [FiniteDimensional ℝ X] [Fintype I] (B : Basis I ℝ X)

theorem composite (hg : Curve n g) (hW : ∀ i < d, Form (i+1) (W i))
    (hd : d*n ≤ m) (hy : 0 < y) :
    extract m 1 (fun t => evaluate W (g t) d y) =
      y^8 • ∑ b, B.repr ((y^8)⁻¹ • extract n 1 g) b •
        evaluate (direction W (B b)) (g 0) d y := by
  have ht (b : I) : y^8 * B.repr ((y^8)⁻¹ • extract n 1 g) b =
      B.repr (extract n 1 g) b := by
    rw [map_smul,Finsupp.smul_apply,smul_eq_mul,mul_inv_cancel_left₀ (pow_pos hy _).ne']
  simp only [evaluate,extract_total,extract_const_smul]
  conv_rhs =>
    rw [smul_sum]
    simp only [smul_smul,ht]
    simp only [smul_sum]
    rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [chain B (hW i.val i.isLt) hg ((Nat.mul_le_mul_right _ i.isLt).trans hd),smul_sum]
  exact sum_congr rfl fun b _ => smul_comm ..

omit [FiniteDimensional ℝ X] in
theorem direct (hW : ∀ i < d, Form (i+1) (W i))
    (hd : d ≤ m) (x v : X) (y : ℝ) :
    extract m 1 (fun t => evaluate W (y^8 • (x+t • v)) d y) =
      y^8 • evaluate (direction W v) (y^8 • x) d y := by
  have h₀ (t : ℝ) : y^8 • (x+t • v) = y^8 • x+t • y^8 • v := by rw [smul_add,smul_comm t]
  simp only [evaluate,h₀,extract_total,extract_const_smul,smul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hf := hW i.val i.isLt
  have he := (Curve.line hf (y^8 • x) (y^8 • v) ((show i.val+1 ≤ d from i.isLt).trans hd)).derivative.unique
    (Curve.line hf (y^8 • x) (y^8 • v) le_rfl).derivative
  change _ = slope (i.val+1) (W i.val) (y^8 • x) (y^8 • v) at he
  rw [he,Perturb.slope_smul hf]
  exact smul_comm ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent
end
