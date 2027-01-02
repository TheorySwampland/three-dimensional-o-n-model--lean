module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Halo.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Husk
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Probe each annular functional against the prescribed outer templates. The geometric cost is independent of the template label and is summable after the half discount. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Halo

open Filter MeasureTheory Network
open Network.Flow (Frame Wide Tuning Sphere Rooted Hulled)
open Time (Fits Enclosed Margin height rootHeight extent)
open QFTInfra.Foundation (Point radius)
open Real (exp log)
open scoped Topology Classical

variable {κ : Type} {F : Frame κ} {N : Tuning κ} {z : Rooted}
    {j : ℕ} {y : Point 2} {δ : ℝ}

open Flow.Room (Ample)
open Finset

variable [Fintype κ] (a : Ample F N F.bound) (hf : Flow.Fit F)
    (hp : Flow.Slot.Placement F (1/3)) (hd : Margin F δ) (α : Wide) (c : Fin 2)

def test (i : κ) (j : ℕ) : Table.Map Hulled →L[ℝ] ℝ :=
  ∑ w, F.ends.left i w • integral a hf hp (z := F.sample N w c)
    (a.margins.sample hf hp w c) hd α j

def amount (F : Frame κ) (N : Tuning κ) (δ : ℝ) (α : Wide) (c : Fin 2) (i : κ) :=
  ∑ w, |F.ends.left i w| * (F.bound * price F N α δ (F.sample N w c))

omit [Fintype κ] in
theorem amount_nonneg (F : Frame κ) (N : Tuning κ) (δ : ℝ) (α : Wide) (c : Fin 2) (i : κ) :
    0 ≤ amount F N δ α c i :=
  sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _)
    (mul_nonneg F.bound_nonneg (price_nonneg ..))

omit [Fintype κ] in
theorem test_bound (i : κ) (j : ℕ) :
    ‖test a hf hp hd α c i j‖ ≤ amount F N δ α c i * (3/2)^j := by
  rw [test,amount,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun w _ => ?_)
  rw [norm_smul,Real.norm_eq_abs,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (integral_bound a hf hp (a.margins.sample hf hp w c) hd α j) (abs_nonneg _)

def probe (j : ℕ) : Table.Map Hulled →L[ℝ] (κ ⊕ Fin 2) → ℝ :=
  ContinuousLinearMap.pi (Sum.elim (fun i => test a hf hp hd α c i j) (fun _ => 0))

def payment (F : Frame κ) (N : Tuning κ) (δ : ℝ) (α : Wide) (c : Fin 2) :=
  ∑ i, amount F N δ α c i

theorem payment_nonneg (F : Frame κ) (N : Tuning κ) (δ : ℝ) (α : Wide) (c : Fin 2) :
    0 ≤ payment F N δ α c :=
  sum_nonneg fun _ _ => amount_nonneg ..

theorem probe_bound (j : ℕ) :
    ‖probe a hf hp hd α c j‖ ≤ payment F N δ α c * (3/2)^j := by
  have h := payment_nonneg F N δ α c
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun T =>
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
  rintro (i | d)
  · have hi : amount F N δ α c i ≤ payment F N δ α c :=
      single_le_sum (f := amount F N δ α c) (fun _ _ => amount_nonneg ..) (mem_univ i)
    exact ((test a hf hp hd α c i j).le_opNorm T).trans
      (mul_le_mul_of_nonneg_right ((test_bound a hf hp hd α c i j).trans
        (mul_le_mul_of_nonneg_right hi (by positivity))) (norm_nonneg T))
  change ‖(0:ℝ)‖ ≤ _
  rw [norm_zero]
  positivity

omit [Fintype κ] in
theorem probe_apply (j : ℕ) (X : Table.Map Hulled) (i : κ) :
    probe a hf hp hd α c j X (.inl i) =
      ∑ w, F.ends.left i w * integral a hf hp (z := F.sample N w c)
        (a.margins.sample hf hp w c) hd α j X := by
  change test a hf hp hd α c i j X = _
  rw [test,_root_.sum_apply]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Halo
end
