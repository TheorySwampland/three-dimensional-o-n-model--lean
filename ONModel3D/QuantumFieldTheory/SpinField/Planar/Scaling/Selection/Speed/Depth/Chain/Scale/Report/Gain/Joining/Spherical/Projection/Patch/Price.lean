module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Arm.Gap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! At its native scale a fixed template has a bounded gap. Below
a fixed fraction of this scale the covered set is empty. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Network Network.Flow
open Mixed (Graph)
open Letter.Period.Magnetic (N)

namespace Registration

variable {κ : Type} {F : Frame κ} {I J : Type} {n b : ℕ}
    {L D A p B s H r σ : ℝ}


open Critical (Spacing)
open Atlas (Space)
open QFTInfra.Foundation (Point radius)

namespace Patch

variable {v w : Space} {a : Spacing} {g : Graph}

open Arm (Anchor)
variable {M : Model F} {K C δ : ℝ} {t ρ : Spacing} {d : Flow.Pattern}


open MeasureTheory Atlas

theorem empty_gap (g : Graph) (h : ∀ i, s < g.initialScale i) : g.gap s = 0 := by
  unfold Graph.gap Gap.total
  refine (setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (0:ℝ))
    fun r hr => ?_).trans (integral_zero ..)
  have he : Gap.cover g.point g.initialScale r = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨i,hi,_⟩ := Set.mem_iUnion.mp hz
    exact (h i).not_ge (hi.trans hr.2)
  simp only [Gap.density,Gap.mass,he,measureReal_empty,zero_div]

def fraction (t : Spacing) (K : ℝ) := min 1 (t.val*K/10)

theorem fraction_pos (t : Spacing) (h : 0 < K) : 0 < fraction t K :=
  lt_min one_pos (div_pos (mul_pos t.property h) (by norm_num))

theorem no_gap (h : Anchor w) (t : Spacing)
    (hs : 0 < s) (hr : ρ.val = K*s) (hu : ρ.val ≤ 1/4)
    (hd : ∀ i, radius (d.point i) ≤ 4) :
    (image h ρ t d).gap (fraction t K*s) = 0 := by
  apply empty_gap
  intro i
  change Fin d.size at i
  rw [initial]
  have hm := mul_pos t.property ρ.property
  have hi := mul_le_mul_of_nonneg_right (near h hu (hd i)) hm.le
  have hx := mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) (t.val*K/10)) hs.le
  unfold fraction
  rw [hr] at hi hm ⊢
  linarith only [hi,hx,hm]

def cost (M : Model F) (t : Spacing) (K : ℝ) (d : Flow.Pattern) :=
  M.cost^d.size * exp (M.loss * (1 + (d.size:ℝ) + gapRate F.ratio.val *
    (rootCost (M.radius / fraction t K) * log (1 / fraction t K))))

variable {u : I → Space} {x : I}

theorem bound (h : Anchor (u x))
    (hk : 0 < K) (hs : 0 < s) (hr : ρ.val = K*s) (hu : ρ.val ≤ 1/4)
    (hd : ∀ i, radius (d.point i) ≤ 4)
    (he : M.Valid u s {x} (image h ρ t d)) :
    M.price s (image h ρ t d) ≤ cost M t K d := by
  have ha := fraction_pos t hk
  have hf := mul_le_of_le_one_left hs.le (show fraction t K ≤ 1 from min_le_left ..)
  have hx (i : Fin d.size) : dist ((image h ρ t d).point i) (u x) ≤
      M.radius / fraction t K * (fraction t K*s) := by
    rw [← mul_assoc,div_mul_cancel₀ _ ha.ne']
    exact (le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans M.guard_pos)
      ((image h ρ t d).final_pos F.ratio_ge i).le)).trans (Arm.old he i)
  have hg := Arm.cap (g := image h ρ t d) h.unit hx (div_nonneg M.radius_pos.le ha.le) (mul_pos ha hs) hf
  rw [no_gap h t hs hr hu hd,zero_add,
    show s/(fraction t K*s) = 1/fraction t K by field_simp] at hg
  have hc : count (image h ρ t d).word.2 = 0 := sum_eq_zero fun _ _ => rfl
  rw [Model.price,Model.extent,hc,pow_zero,mul_one,Nat.cast_zero,add_zero]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hg (gapRate_pos _).le)) M.loss_pos.le))
      (pow_pos M.cost_pos _).le

end Patch


end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
