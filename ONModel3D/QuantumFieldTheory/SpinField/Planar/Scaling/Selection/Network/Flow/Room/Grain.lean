module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Clearance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The kernel of every local shell has uniformly bounded mass. In the bulk it is paid for by the original diagram size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room

open Real (exp log)
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Volume (unitVolume unitVolume_pos)
open Filter
open scoped Classical

variable {A B C D E K L M R r d a c ε : ℝ} {k l m n i j : ℕ} {q s : Sphere}
    {u v w : Family}
variable {κ : Type} {F : Frame κ} {b : Fin F.ends.count} {z : Fin w.1}
variable {N : Tuning κ}
open scoped Topology
variable {x y : Point 2}

open MeasureTheory Set
open Volume (center Space)
open scoped ENNReal

variable {Q : Type} {σ : Q → Family} {Z : Set (Q × Point 2)} {p : Q}

def MassAt (F : Frame κ) (N : Tuning κ) (K : ℝ) (w : Family)
    (S : Set (Point 2)) (a : ℝ) : Prop :=
  ∫⁻ y, ‖S.indicator (fun x => ((F.around N.fine w x).2.val^3)⁻¹) y‖ₑ ≤ ENNReal.ofReal (K*a)

theorem MassAt.fair [MeasurableSpace Q] {f : Q → ℝ} {l : ℕ}
    (h : MassAt F N K (σ p) {y | (p,y) ∈ Z} (f p)) (i : Fin l) :
    Fair volume (F.grain N.fine σ Z) (fun t => f t.1) K (p,i) := by
  refine le_trans (lintegral_mono fun y => ?_) h
  by_cases hy : (p,y) ∈ Z
  · simp only [Frame.grain,indicator_of_mem hy,
      indicator_of_mem (show y ∈ {x | (p,x) ∈ Z} from hy),le_refl]
  simp only [Frame.grain,indicator_of_notMem hy,
    indicator_of_notMem (show y ∉ {x | (p,x) ∈ Z} from hy),le_refl]

theorem grain_bound (F : Frame κ) (N : Tuning κ) (hw : w.1 ≠ 0)
    (hr : 0 < r) (hL : 0 < L) (hy : r ≤ L*clearance w y) :
    ‖((F.around N.fine w y).2.val^3)⁻¹‖ ≤ (L*reduction F N)^3 * (r^3)⁻¹ := by
  have hg : 0 < (F.around N.fine w y).2.val := (F.around N.fine w y).2.property
  have hd := (mul_le_mul_of_nonneg_left (clearance_lt F N hw y).le hL.le)
  rw [← mul_assoc] at hd
  rw [Real.norm_eq_abs,abs_of_pos (by positivity),← div_eq_mul_inv,le_div_iff₀ (by positivity),
    inv_mul_eq_div,div_le_iff₀ (by positivity),← mul_pow]
  exact pow_le_pow_left₀ hr.le (hy.trans hd) _

variable {S : Set (Point 2)}

theorem Ample.ball (h : Ample F N K) (hw : w.1 ≠ 0) (hr : 0 < r)
    (hs : ∀ y ∈ S, radius (y-x) < extent F N*r)
    (hv : ∀ y ∈ S, r ≤ extent F N*clearance w y) : MassAt F N K w S 1 := by
  have hL := extent_pos F N
  have hR := reduction_pos F N
  refine (local_volume hr (pow_nonneg (mul_pos hL hR).le 3) hL hs
    (fun y hy => grain_bound F N hw hr hL (hv y hy))).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_one]
  exact h.bounds.ball

theorem Ample.mass (h : Ample F N K) (hw : w.1 ≠ 0)
    (hd : ∀ y ∈ S, clearance w y < extent F N*breadth F.ratio.val w.2) :
    MassAt F N K w S (expense F.ratio.val w.2) := by
  let T := {z | reach (centers w) (units w) z < extent F N*breadth F.ratio.val w.2}
  let f (z : Space) := ENNReal.ofReal ((reach (centers w) (units w) z)^3)⁻¹
  let g := T.indicator f
  have hv : ∫⁻ y, g (center y) = ∫⁻ y, g y :=
    (PiLp.volume_preserving_toLp (Fin 3)).lintegral_comp_emb
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding g
  have hm : MeasurableSet T := measurableSet_lt measurable_reach measurable_const
  have hR := reduction_pos F N
  refine le_trans (b := ∫⁻ y, ENNReal.ofReal ((reduction F N)^3) * g (center y))
    (lintegral_mono fun y => ?_) ?_
  · by_cases hy : y ∈ S
    · have ht : center y ∈ T := (clearance_eq w y).symm.trans_lt (hd y hy)
      have he : g (center y) = ENNReal.ofReal ((clearance w y)^3)⁻¹ := by
        unfold g
        rw [indicator_of_mem ht f,clearance_eq]; rfl
      rw [indicator_of_mem hy,Real.eNorm_eq_ofReal_abs,← Real.norm_eq_abs,
        he,← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      simpa only [one_mul] using
        grain_bound F N hw (clearance_pos hw y) one_pos (le_of_eq (one_mul _).symm)
    rw [indicator_of_notMem hy,eNorm_zero]
    exact zero_le
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,hv,show g = T.indicator f from rfl,
    lintegral_indicator hm]
  refine (mul_le_mul_of_nonneg_left (reach_integral F.ratio_ge hw (extent_one F N)) zero_le).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity),← mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h.bounds.bulk (size_pos _ _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
