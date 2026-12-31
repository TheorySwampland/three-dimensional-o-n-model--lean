module

public import ONModel3D.StatisticalMechanics.Cylinder.Posterior.Union
public import ONModel3D.StatisticalMechanics.Cylinder.Posterior.Rate
import ONModel3D.StatisticalMechanics.PhaseDiagram.Magnetization

/-! The signed covariance averaged over the actual periodic spin law.
The same constants work for every projected axis making angle at most
π/3 with the field. The logarithmic cutoff is applied downstream. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Posterior

open PhaseDiagram Stiffness.Mark MeasureTheory
open Stiffness.Frozen (success success_pos success_le)
open Real (exp)
open Direction (north)
open scoped InnerProductSpace

variable {N : ℕ+} {β W : ℝ}

theorem estimate (hN : 2 ≤ N.val) (hβ : 0 < β) (hm : 0 < spontaneousMagnetization N β)
    (P : ℕ) (hW : 0 < W) (hb : Spread.Bounds N β P W) :
    ∃ r : ℕ, 1 ≤ r ∧ ∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧ Estimate N β P r c C δ := by
  have hn : 0 < (N.val:ℝ) := Nat.cast_pos.mpr ((by decide : 0 < 2).trans_le hN)
  obtain ⟨Q⟩ := plan hm (mul_pos hW hn)
  obtain ⟨η,hη,hw⟩ := Scatter.amplitude_bound N β Q.r
  have hq : success (β * (η*η)) Q.r ∈ Set.Ioc (0:ℝ) 1 :=
    ⟨success_pos (by positivity) _,success_le ..⟩
  obtain ⟨c,C,hc,hC,hcost⟩ := rate hq Q.cost
  refine ⟨Q.r,Q.radius,c,C,Q.δ,hc,hC,Q.precision,?_⟩
  intro L a b d hs R k A hf hR hi h hh hh' v hv x y hy
  let p := High.box a b d
  let μ := Ghost.law N β p h
  let m := spontaneousMagnetization N β
  let g := along v.val (fun _ : High.Torus a b d => h • (north N).val)
  have hg (i) : 0 ≤ g i := by
    rw [show g i = h * ⟪v.val,(north N).val⟫_ℝ from real_inner_smul_right ..]
    exact mul_nonneg hh ((by norm_num : (0:ℝ) ≤ 1/2).trans hv)
  obtain ⟨hu,hl⟩ := projected_mem (spontaneousMagnetization_mem_Icc N β) hv
  have he : 0 ≤ loss μ m Q.δ := measureReal_nonneg
  have hE : 0 ≤ 2 * (exp (-Scalar.badRate * k) + exp (Q.cost * k) * loss μ m Q.δ) :=
    by positivity
  have hd := hw v x p (show |h| ≤ 1 by rwa [abs_of_nonneg hh]) hf hi
  refine (hf.average μ Q.radius hi hy hβ.le hg hη.le hu Q.tilt.le hE ?_).trans
    (hcost hf.positive hd he)
  intro C hC S hS hk
  exact Q.subfamily hm hu hl hb hs hf hR hi x h hC hS hk

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Posterior
