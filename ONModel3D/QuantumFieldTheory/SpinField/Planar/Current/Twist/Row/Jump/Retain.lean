module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Remove
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Lower.Physical
import ONModel3D.StatisticalMechanics.Stiffness.Compact.Local

/-! The retained endpoint set in `twoleg/jump.md` (7). A small
magnetic loss can leave at most half the sampling sites with a
deficient ordinary row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump

open NonGaussian.Bridge StatisticalMechanics PhaseDiagram Decay.Radial
open Scaling.Thermal Scaling.Thermal.Length
open Scaling.Thermal.Length.Weak.Lower (bad)
open NonGaussian (betaChi)

variable {I E : Type} [Fintype I] [Fintype E] (G : NonGaussian.Bridge.Graph I E)
    (q : I → ℝ) (P : Site → I)
    {β c ξ : ℝ} {s t L : ℕ} {z : Site} {D : Finset Site}

def selected (β c : ℝ) (D : Finset Site) (s L t : ℕ) (z : Site) :=
  keep s L t z (total G q P D) (fun v => c * D.card * guide β z v)

theorem selected_subset : selected G q P β ξ D s L t z ⊆ box (3*s) :=
  Finset.filter_subset _ _

theorem half (hβ : β ∈ Set.Ioc 0 betaChi) (hc : 0 ≤ c)
    (hb : ((bad G q P D s (c * X β s)).card:ℝ) ≤ D.card / 2) :
    c/2 * X β s * D.card ≤ ∑ v ∈ box (3*s), total G q P D v := by
  let B := bad G q P D s (c * X β s)
  have hB : B ⊆ D := Finset.filter_subset _ _
  have he : (D.card:ℝ) / 2 ≤ ((D \ B).card:ℝ) := by
    rw [Finset.card_sdiff_of_subset hB, Nat.cast_sub (Finset.card_le_card hB)]
    exact le_sub_comm.mpr (by linarith only [show (B.card:ℝ) ≤ D.card/2 from hb])
  unfold total
  rw [Finset.sum_comm]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.sdiff_subset (s := D) (t := B))
    (fun _ _ _ => Finset.sum_nonneg fun _ _ => response_nonneg ..))
  have hu := mul_le_mul_of_nonneg_left he (mul_nonneg hc (positive hβ s).le)
  refine le_trans (by linarith only [hu] :
    c/2 * X β s * D.card ≤ ((D \ B).card:ℝ) * (c * X β s)) ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i hi => le_of_not_gt fun hb' => ?_
  exact (Finset.mem_sdiff.mp hi).2
    (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1,hb'⟩)

def share (c : ℝ) (β : ℝ) (s : ℕ) : ℝ := c/1372 * (X β s / (s:ℝ)^3)

theorem selected_bound (hβ : β ∈ Set.Ioc 0 betaChi) (hs : 1 ≤ s) (hc : 0 ≤ c)
    (hz : z ∈ box (2*s)) (hi : ∀ i ∈ D, i-z ∈ box (3*t))
    (hξ : 0 ≤ ξ) (hu : ξ * (127:ℝ)^3 ≤ c/8)
    (hb : ((bad G q P D s (c * X β s)).card:ℝ) ≤ D.card / 2)
    (hh : ∀ i ∈ D, ∀ v ∈ box (3*s),
      response G q (P i) (P v) ≤ 2 * spinTwoPoint (XY.freeState β) (v-i))
    (hn : 2 * X β ((L+3)*t) ≤ c/8 * X β s) :
    share c β s * (box (3*s)).card * D.card ≤
      ∑ v ∈ selected G q P β ξ D s L t z, ∑ i ∈ D, response G q (P i) (P v) := by
  have h := remaining hβ hz hξ hu (total_nonneg G q P D) (half G q P hβ hc hb)
    ((near_sum G q P hβ hi hh).trans (mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg _)))
  refine le_trans ?_ h
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  have hx := positive hβ s
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold share
  refine (mul_le_mul_of_nonneg_left (Stiffness.Compact.box_card_le 3 hs) (by positivity)).trans_eq ?_
  push_cast
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump
end
