module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Strip.Center


/-! The finitely many evaluations pay one common scalar bound for all insertion counts and letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Strip

open Finset Reference UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Update (Layers)
open Meet.Taylor (table)
open Real (exp)
open scoped Classical

variable {A I : Type} {m N n s r d k : ℕ} {u : Site} {M D B c δ : ℝ}

open Update.Power (weight)
open Node (flow)

def nodes (n : ℕ) := range ((n+1)^2+1)

def size (n : ℕ) (t : ℝ) := 1 + ∑ i : Fin (n+1), |t^(i.val+1)|

def factor (n : ℕ) (j : ℕ) :=
  |Update.Power.weight ((n+1)^2) (n+1) j| * size n j ^(n+1)

def majorant (n : ℕ) := 1 + ∑ j ∈ nodes n, factor n j

theorem size_one (n : ℕ) (t : ℝ) : 1 ≤ size n t :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)

theorem factor_nonneg (n j : ℕ) : 0 ≤ factor n j :=
  mul_nonneg (abs_nonneg _) (pow_nonneg (zero_le_one.trans (size_one n _)) _)

theorem majorant_pos (n : ℕ) : 0 < majorant n :=
  add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun j _ => factor_nonneg n j)

theorem bound (hD : 1 ≤ D) (hd : d ≤ n) {j : ℕ} (hj : j ∈ nodes n)
    {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    |Update.Power.weight ((n+1)^2) (n+1) j| * ((size n j*D)^(d+1)*x) ≤
      majorant n * D^(n+1) * y := by
  have h : 1 ≤ size n j * D := one_le_mul_of_one_le_of_one_le (size_one _ _) hD
  have hb : factor n j ≤ majorant n :=
    (single_le_sum (f := factor n) (fun i _ => factor_nonneg n i) hj).trans
      (le_add_of_nonneg_left zero_le_one)
  have ha := pow_le_pow_right₀ h (Nat.succ_le_succ hd)
  rw [← mul_assoc]
  refine mul_le_mul ?_ hy hx (mul_nonneg (majorant_pos _).le
    (pow_nonneg (zero_le_one.trans hD) _))
  refine (mul_le_mul_of_nonneg_left ha (abs_nonneg _)).trans ?_
  rw [mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hb (pow_nonneg (zero_le_one.trans hD) _)

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {H : ℕ → Layers A}

theorem flow_decays (hk : 0 < k) (hD : 1 ≤ D)
    (h : ∀ i ≤ n, Decays q k δ D (H i)) (t : ℝ) :
    Decays q k δ (size n t*D) (flow H (n+1) t) := by
  have hf (i : Fin (n+1)) (_ : i ∈ univ) :=
    (h i.val (Nat.le_of_lt_succ i.isLt)).scale (t^(i.val+1))
  refine (Decays.sum (D := fun i : Fin (n+1) => |t^(i.val+1)| * D)
    (f := fun i : Fin (n+1) => t^(i.val+1) • H i.val) hf hk).mono le_rfl le_rfl ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (zero_le_one.trans hD)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Strip
end
