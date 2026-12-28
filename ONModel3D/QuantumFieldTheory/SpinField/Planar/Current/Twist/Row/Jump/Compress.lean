module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Window
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Radius
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Position

/-! Pay for deleting the far labels with too small a response.
Each coordinate is rounded towards zero on the scale 64. The
remainder gives a fixed multiplicity independently of the radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump

open StatisticalMechanics.PhaseDiagram Decay.Radial
open Scaling.Thermal Scaling.Thermal.Length
open Critical.Drop (axial)
open NonGaussian (betaChi)

def shrink (x : Site) : Site :=
  fun i => if x i < 0 then -((-x i)/64) else x i / 64

def remainder (x : Site) : Site := fun i => x i - 64 * shrink x i

theorem shrink_coord (x : Site) (i : Fin 3) : 64 * (shrink x i).natAbs ≤ rad x := by
  have h := natAbs_le_rad x i
  unfold shrink
  split <;> omega

theorem remainder_radius (x : Site) : rad (remainder x) ≤ 63 := by
  rw [rad_le_iff]
  intro i
  unfold remainder shrink
  split <;> omega

theorem shrink_sum (x : Site) : (∑ i, (shrink x i).natAbs) ≤ rad x / 16 := by
  rw [Fin.sum_univ_three]
  have h₀ := shrink_coord x 0
  have h₁ := shrink_coord x 1
  have h₂ := shrink_coord x 2
  omega

variable {β : ℝ} {s : ℕ} {z : Site}

def guide (β : ℝ) (z v : Site) : ℝ := axial (XY.freeState β) (rad (v-z)/16)

theorem guide_pos (hβ : β ∈ Set.Ioc 0 betaChi) (z v : Site) : 0 < guide β z v :=
  free_axial_pos hβ.1 _

theorem guide_le (hβ : β ∈ Set.Ioc 0 betaChi) (z v : Site) :
    guide β z v ≤ spinTwoPoint (XY.freeState β) (shrink (v-z)) := by
  have h := NonGaussian.Charge.harmonic_axis_le hβ.1.le (XY.freeState_free hβ.1.le)
    (.inl rfl) (shrink_sum (v-z))
  rw [NonGaussian.Charge.harmonic_one,NonGaussian.Charge.harmonic_one] at h
  exact h

private theorem guide_sum_of (hβ : β ∈ Set.Ioc 0 betaChi) (hz : z ∈ box (2*s))
    (T : Finset Site) (hT : ∀ x, remainder x ∈ T) :
    (∑ v ∈ box (3*s), guide β z v) ≤ (T.card:ℝ) * X β s := by
  let f (v : Site) := (remainder (v-z), shrink (v-z))
  have hi : Function.Injective f := by
    intro u v he
    have he₁ : remainder (u-z) = remainder (v-z) := congrArg Prod.fst he
    have he₂ : shrink (u-z) = shrink (v-z) := congrArg Prod.snd he
    suffices u-z = v-z from sub_left_inj.mp this
    funext i
    have h := congrFun he₁ i
    rw [remainder,remainder,he₂] at h
    exact sub_left_inj.mp h
  have hm (v) (hv : v ∈ box (3*s)) : f v ∈ T ×ˢ box s := by
    refine Finset.mem_product.mpr ⟨hT (v-z),mem_box_iff.mpr (rad_le_iff.mpr fun i => ?_)⟩
    have hx := shrink_coord (v-z) i
    have ht : rad (v-z) ≤ 3*s + 2*s := by
      rw [sub_eq_add_neg]
      exact (rad_add_le _ _).trans (add_le_add (mem_box_iff.mp hv)
        ((rad_neg z).le.trans (mem_box_iff.mp hz)))
    change (shrink (v-z) i).natAbs ≤ s
    omega
  have h : (∑ v ∈ box (3*s), guide β z v) ≤
      ∑ p ∈ T ×ˢ box s, spinTwoPoint (XY.freeState β) p.2 := by
    refine Finset.sum_le_sum_of_injOn f hi.injOn ?_ (fun v _ => guide_le hβ z v)
      (fun _ _ _ => (free_regular hβ).nonneg _)
    exact Finset.image_subset_iff.mpr hm
  simp only [Finset.sum_product, Finset.sum_const, nsmul_eq_mul] at h
  exact h

private theorem guide_sum_box (hβ : β ∈ Set.Ioc 0 betaChi) (hz : z ∈ box (2*s))
    (N : ℕ) (hN : 63 ≤ N) :
    (∑ v ∈ box (3*s), guide β z v) ≤ (2 * (N:ℝ) + 1)^3 * X β s := by
  have hu := guide_sum_of hβ hz (box N) (fun x =>
    mem_box_iff.mpr ((remainder_radius x).trans hN))
  rw [Pressure.box_card] at hu
  push_cast at hu
  exact hu

theorem guide_sum (hβ : β ∈ Set.Ioc 0 betaChi) (hz : z ∈ box (2*s)) :
    (∑ v ∈ box (3*s), guide β z v) ≤ (127:ℝ)^3 * X β s := by
  simpa only [Nat.cast_ofNat, show 2*(63:ℝ)+1 = 127 by norm_num] using
    guide_sum_box hβ hz 63 le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump
end
