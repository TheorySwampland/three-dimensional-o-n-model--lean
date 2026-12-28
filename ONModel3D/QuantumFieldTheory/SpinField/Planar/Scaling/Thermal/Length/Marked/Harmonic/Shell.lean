module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Harmonic.Row

/-! A common positive-octant shell works for every observation in
the smaller cube. Both endpoint sums count actual sites with unit
multiplicity, without any scaling limit or axial density assumption. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Harmonic

open Filter NonGaussian Bridge
open Collision (State)
open Collision.Fusion (A B)
open Collision.Fusion.Estimate (H)
open StatisticalMechanics.PhaseDiagram
open Return (Active)

variable {ν : State} {p ρ C : ℝ} {R : ℕ} {z : Site} {U : Finset Site}

private theorem enlarge (hz : z ∈ box (R/2)) (hu : U ⊆ box (5*R/2))
    (g f : Site → ℝ) (hf : ∀ x, 0 ≤ f x)
    (he : ∀ u ∈ U, g u ≤ f (move R z u)) :
    ∑ u ∈ U, g u ≤ ∑ x ∈ region R, f x := by
  have hs : U.image (move R z) ⊆ region R := by
    intro x hx
    obtain ⟨u,h,rfl⟩ := Finset.mem_image.mp hx
    exact move_mem hz (hu h)
  refine (Finset.sum_le_sum he).trans ?_
  rw [← Finset.sum_image (move_injective R z).injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg hs fun x _ _ => hf x

theorem relocate (hν : Active ν) (hz : z ∈ box (R/2)) (hu : U ⊆ box (5*R/2)) :
    (∑ u ∈ U, ∑ v ∈ box (5*R/2), H ν (anchor R) u v) ≤
      ∑ x ∈ region R, ∑ y ∈ region R, fourPoint ν x y z z := by
  refine enlarge hz hu _ _ (fun x => Finset.sum_nonneg fun y _ => four_nonneg hν x y z)
    (fun u _ => ?_)
  exact enlarge hz (Finset.Subset.refl _) _ _ (fun y => four_nonneg hν _ y z)
    fun v _ => (translate hν R z u v).le

theorem average (hp : 0 < p) (hC : 1 ≤ C) (hρ : 3/2 < ρ) (hρ' : ρ < 3) :
    ∃ c > (0:ℝ), ∀ᶠ i : ℕ in atTop, ∀ β : Band,
      let ν := XY.freeState (β:ℝ)
      let r := (2:ℕ)^i
      Charge.Regular (boxSum ν) p C r → Charge.Regular (B ν) (-ρ) C r →
      ∀ z ∈ box (r/2), c * (r:ℝ)^6 * (A ν r * B ν r) ≤
        ∑ x ∈ region r, ∑ y ∈ region r, fourPoint ν x y z z := by
  obtain ⟨δ,a,hδ,ha,h⟩ := rows hp hC hρ hρ'
  refine ⟨δ*a,mul_pos hδ ha,?_⟩
  filter_upwards [h] with i hi β
  intro ν r hx hb z hz
  have hν := Active.band β
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨U,hu,hv,hs⟩ := hi β hx hb
  have ht := Finset.card_nsmul_le_sum U _ _ hs
  rw [nsmul_eq_mul] at ht
  have hA := hν.A_pos hr
  have hB := hν.amplitude_pos r
  refine le_trans ?_ (ht.trans (relocate hν hz hu))
  rw [show δ*a*(r:ℝ)^6*(A ν r*B ν r) =
    δ*(r:ℝ)^3 * (a*(r:ℝ)^3*(A ν r*B ν r)) by ring]
  exact mul_le_mul_of_nonneg_right hv
    (mul_nonneg (by positivity) (mul_pos hA hB).le)

theorem shell (hp : 0 < p) (hC : 1 ≤ C) (hρ : 3/2 < ρ) (hρ' : ρ < 3) :
    ∃ c > (0:ℝ), ∀ᶠ i : ℕ in atTop, ∀ β : Band,
      let ν := XY.freeState (β:ℝ)
      let r := (2:ℕ)^i
      Charge.Regular (boxSum ν) p C r → Charge.Regular (B ν) (-ρ) C r →
      ∃ W : Finset Site, W ⊆ box (9*r) ∧ (∀ z ∈ W, 0 ≤ z ∧ (r:ℤ) ≤ z 0) ∧
        c * (r:ℝ)^6 * (A ν r * B ν r) ≤ ∑ z ∈ W, ∑ w ∈ W, fourPoint ν 0 0 z w := by
  obtain ⟨c,hc,h⟩ := average hp hC hρ hρ'
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with i hi β
  intro ν r hx hb
  refine ⟨region r,subset_box _,fun z hz => positive hz,?_⟩
  exact (hi β hx hb 0 (Critical.mem_box_norm.mpr (by simp))).trans_eq
    (Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ =>
      fourPoint_swap ν z w 0 0)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Harmonic
