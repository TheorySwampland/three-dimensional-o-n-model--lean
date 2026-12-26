module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito.Envelope
import Mathlib.Tactic

/-! Continuity of the coefficients, the increments and the endpoint correction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito

open Mesh Elliptic Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {f : Scalar ι} {V : Vector ι}
    {b C s : ℝ} {n : ℕ} {j : Fin (2*n)} (h : Control b f V C)

namespace Control

include h

theorem continuous_coefficient (hs : s ∈ slab b) (i l : ι) :
    Continuous (fun x => coefficient f V s x i l) :=
  ((continuous_D (Divergence.D_c1 (h.space _ hs) i) l).div_const 2).sub
    (continuous_D (h.field _ hs i) l)

theorem continuous_boundary {k : ℕ} (hk : time b n k ∈ slab b) :
    Continuous (fun W => boundary V b n W k) := by
  refine continuous_const.mul (continuous_finsetSum univ fun i _ => ?_)
  exact (((continuous_apply i).comp (continuous_X k)).div_const _).mul
    ((h.field _ hk i).continuous.comp (continuous_X k))

theorem continuous_fluctuation (hs : time b n j.val ∈ slab b) :
    Continuous (fluctuation f V b n j) := by
  refine continuous_finsetSum univ fun i _ => continuous_finsetSum univ fun l _ => ?_
  refine ((h.continuous_coefficient hs i l).comp (continuous_X j.val)).mul ?_
  unfold innovation
  fun_prop

theorem continuous_rest (hs : time b n j.val ∈ slab b)
    (ht : time b n j.val + size b n ∈ slab b) :
    Continuous (rest f V b n j) := by
  have hx := continuous_X (ι := ι) (m := 2*n) j.val
  have hy : Continuous (fun W : Sample (2*n) ι => W j) := continuous_apply j
  have hi (i : ι) := (continuous_apply i).comp hy
  refine ((((((h.space _ ht).continuous.comp (hx.add hy)).sub
    ((h.space _ hs).continuous.comp hx)).sub (continuous_const.mul
      ((h.cont _ hs).comp hx))).sub ?_).sub ?_).sub ?_
  · exact continuous_finsetSum univ fun i _ =>
      ((Divergence.D_c1 (h.space _ hs) i).continuous.comp hx).mul (hi i)
  · exact continuous_finsetSum univ fun i _ =>
      (((h.field _ ht i).continuous.comp (hx.add hy)).sub
        ((h.field _ hs i).continuous.comp hx)).mul (hi i)
  exact continuous_finsetSum univ fun i _ =>
    (continuous_finsetSum univ fun l _ =>
      ((h.continuous_coefficient hs i l).comp hx).mul (hi l)).mul (hi i)

end Control

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito
end
