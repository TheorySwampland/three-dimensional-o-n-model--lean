module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Strip.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Location
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Limit

/-! One integer divisor is chosen before passing to a sufficiently
fine mesh. It controls the physical gap, all coordinate widths and
the positions of both corners. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Unit

open Critical Filter QFTInfra.Foundation
open scoped Topology

variable {a : ℕ → Spacing} {e : ℕ → Site × Site} {u v : Point 2} {δ : ℝ} {q : ℕ}

theorem divisor (hw : ∀ j, u j < v j) (hδ : 0 < δ) :
    ∃ q : ℕ, 1 ≤ q ∧ 32 ≤ δ*q ∧
      ∀ j, |u j| < q ∧ |v j| < q ∧ 204 < (v j-u j)*q := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have h : ∀ᶠ q : ℕ in atTop, ∀ j, |u j| < q ∧ |v j| < q ∧ 204 < (v j-u j)*q :=
    eventually_all.mpr fun j => (ht.eventually_gt_atTop _).and
      ((ht.eventually_gt_atTop _).and ((ht.const_mul_atTop (sub_pos.mpr (hw j))).eventually_gt_atTop _))
  exact ((eventually_ge_atTop 1).and
    (((ht.const_mul_atTop hδ).eventually_ge_atTop 32).and h)).exists

theorem coordinates (hu : Tendsto (fun i => location (a i) (e i).1) atTop (𝓝 u))
    (hv : Tendsto (fun i => location (a i) (e i).2) atTop (𝓝 v))
    (hq : ∀ j, |u j| < q ∧ |v j| < q ∧ 204 < (v j-u j)*q) :
    ∀ᶠ i in atTop, ∀ j,
      |(a i).val * (e i).1 j| ≤ q ∧ |(a i).val * (e i).2 j| ≤ q ∧
        204 ≤ ((a i).val * (e i).2 j - (a i).val * (e i).1 j)*q := by
  refine eventually_all.mpr fun j => ?_
  have hl := tendsto_pi_nhds.mp hu j
  have hr := tendsto_pi_nhds.mp hv j
  exact (hl.abs.eventually_le_const (hq j).1).and
    ((hr.abs.eventually_le_const (hq j).2.1).and
      (((hr.sub hl).mul_const (q:ℝ)).eventually_const_le (hq j).2.2))

theorem diverges (ha : Vanishing a) (hq : 1 ≤ q) :
    Tendsto (fun i => Layer.radius (a i)/q) atTop atTop := by
  have ht := Layer.grows.comp (NonGaussian.Ratio.tendsto_atBot_of_vanishing ha)
  refine tendsto_atTop.2 fun n => ?_
  exact (ht.eventually_ge_atTop (n*q)).mono fun _ h => (Nat.le_div_iff_mul_le hq).mpr h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Unit
