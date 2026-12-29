module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Splice.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Clip
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Replace an approximation which reads a whole exterior by a
conditional mean which reads only the given band. Neither the mean
nor the error on the left depends on the size of the outer box. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset MeasureTheory Reference
open Meet.Reading (project positive)
open Meet.Taylor (loss table)
open Real (log)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {κ : ℝ} {W V S : Finset Site}

open Network.Eliminate.Origin.Point.Trim (clip)

theorem splice_loss (hp : ∀ B x, 0 < entries p B x) (h : W ⊆ V) (hS : S ⊆ W)
    {k : ℕ} (hk : 0 < k) (F : (↥W → A) → ℝ) (G : (↥(V \ S) → A) → ℝ) :
    (table p hp W).mean (fun y => |F y - border p W S F (project sdiff_subset y)| ^ k) ≤
      2^(k+1) * ∑ x, splice p h S x *
        |F (project h x) - G (project sdiff_subset x)| ^ k := by
  let f := fun y => |F y - border p W S F (project sdiff_subset y)| ^ k
  let u := fun y z => |F y - G z| ^ k
  let hD : W \ S ⊆ V \ S := sdiff_subset_sdiff h (Subset.refl S)
  change (∑ y, entries p W y * f y) ≤ 2^(k+1) * ∑ x : ↥V → A, splice p h S x *
    u (project h x) (project sdiff_subset x)
  rw [← splice_inner h hS p hp f,splice_sum h hS p (fun y _ => f y),splice_sum h hS p u,
    mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [mul_left_comm ((2:ℝ)^(k+1))]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_)
    (border_loss hp W S hk F (project hD z) (G z))) (hp _ _).le
  refine sum_congr rfl fun y hy => ?_
  unfold f
  rw [(mem_filter.mp hy).2]

theorem compress (hp : ∀ B x, 0 < entries p B x) (h : W ⊆ V) (hS : S ⊆ W)
    {k : ℕ} (hk : 0 < k) {T : ℝ} (hT : 0 < T) (F : (↥W → A) → ℝ) (G : (↥(V \ S) → A) → ℝ) :
    (table p hp W).mean (fun y => |F y - border p W S F (project sdiff_subset y)| ^ k) ≤
      2^(k+1) * (2^k * ((table p hp W).mean (fun y => |F y| ^ (2*k)) / T^k +
        ((table p hp V).mean (fun x => |F (project h x) - G (project sdiff_subset x)| ^ k) +
          (2*T)^k * discrepancy p h S))) := by
  refine (splice_loss hp h hS hk F (fun z => clip T (G z))).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have he := clip_error (S := S) hp h hT.le k F G
  let e := fun x : ↥V → A => |clip T (F (project h x)) - clip T (G (project sdiff_subset x))|^k
  let a := fun y => |F y|^(2*k)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) (by positivity))
  change _ ≤ 2^k * ((∑ y, entries p W y * a y) / T^k +
    ∑ x, splice p h S x * e x)
  rw [← splice_inner h hS p hp a,sum_div,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun x _ => ?_
  have hs : 0 ≤ splice p h S x := (mul_pos (hp _ _) (div_pos (hp _ _) (hp _ _))).le
  refine (mul_le_mul_of_nonneg_left
    (unclip hT k (F (project h x)) (clip T (G (project sdiff_subset x)))) hs).trans_eq ?_
  unfold a e
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
