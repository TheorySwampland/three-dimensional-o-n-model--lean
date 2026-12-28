module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Potential
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Size

/-! # Exact velocities for a joint translation and relative displacement -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Equator.Trace.Difference (delta spike pair thicken loop frame)
open Stress.Fixed.Construction.Displacement renaming step → axisStep
open Stress.Fixed.Construction.Displacement (step_mem negative_mem origin_mem)

open Equator.Trace
open Discrete (Window)
open Discrete.Cover (Layout Plateau cut cut_one box_le shift_plus shift_minus
  wordRadius pairRadius pairFlow pairFlow_near pairFlow_far)

variable {n m H M : ℕ} {a : Spacing} {x : Fin n → Site} {W : Window n}

/-- A compact velocity constant on every enlarged hole gives a
discrete test with no contact term at the boundary of the cutoff. -/
theorem rigid_of_plateau (p : Layout m H M x) (hc : W.χ x = cut m M x)
    (hp : Plateau a H x (W.v x)) (hf : ∀ y ∉ box (M-2), ∀ j, W.v x j y = 0) :
    Rigid a W x (thicken (box M)) where
  marked i := Difference.subset_thicken _ (box_le (Nat.div_le_self M 4) (p.center i))
  support y hy := hf y (fun hz => hy (Difference.subset_thicken _
    (box_le (Nat.sub_le _ _) hz)))
  center i j := hp i j _ (by rw [sub_self]; exact origin_mem _)
  flat y hy i j := by
    rw [hc] at hy
    change W.v x j (y + axisStep i) - W.v x j (y - axisStep i) = 0
    by_cases ho : y ∈ box M
    · have he : ∃ k, y - x k ∈ box (2*m) := by
        by_contra! hn
        exact hy (cut_one p.positive p.pos ho hn)
      obtain ⟨k,hk⟩ := he
      have hu : 2*m+1 ≤ H+1 := by have := p.room; omega
      rw [hp k j _ (box_le hu (shift_plus hk i)),hp k j _ (box_le hu (shift_minus hk i)),
        sub_self]
    have hM : M-2+1 ≤ M := by have := p.pos; omega
    have ha : y+axisStep i ∉ box (M-2) := fun he =>
      ho (box_le hM (by simpa only [add_neg_cancel_right] using
        Construction.Displacement.add_mem he (negative_mem i)))
    have hb : y-axisStep i ∉ box (M-2) := fun he =>
      ho (box_le hM (by simpa only [sub_add_cancel] using
        Construction.Displacement.add_mem he (step_mem i)))
    rw [hf _ ha,hf _ hb,sub_self]

def pairField (a : Spacing) (h : ℝ) : Discrete.Cover.Flow 2 :=
  fun x => pairFlow a (wordRadius a h) (pairRadius a h x) x

def pairWindow (a : Spacing) (m M : ℕ) (hM : 0 < M) (h : ℝ) : Window 2 :=
  Discrete.Cover.window a m M hM (by decide) (pairField a h)

def jointPotential (a : Spacing) (h : ℝ) (x : Fin 2 → Site) : Difference.Tensor :=
  pairPotential a (wordRadius a h) (pairRadius a h x) x

theorem pairField_curl (a : Spacing) (h : ℝ) (x : Fin 2 → Site) :
    pairField a h x = curl (jointPotential a h x) := by
  funext j y
  exact (pair_curl_eq a _ _ x j y).symm

theorem pairField_solenoidal (a : Spacing) (h : ℝ) (x : Fin 2 → Site) (y : Site) :
    Difference.divergence (pairField a h x) y = 0 := by
  rw [pairField_curl,solenoidal]

theorem pairWindow_rigid {x : Fin 2 → Site} {h : ℝ} (hM : 0 < M)
    (ho : 8 * wordRadius a h ≤ M) (p : Layout m (pairRadius a h x) M x) :
    Rigid a (pairWindow a m M hM h) x (thicken (box M)) :=
  rigid_of_plateau p rfl
    (fun _ j _ hy => pairFlow_near a p ho (min_le_left ..) (min_le_right ..) hy j)
    (fun _ hy j => pairFlow_far a p ho (min_le_left ..) hy j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward
end
