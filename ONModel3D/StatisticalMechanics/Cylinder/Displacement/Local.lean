module

public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Clipped

/-! Localize the deterministic strip count to a ball containing the first
source. The ambient volume will still be used for the probability of
truncating the noise, where a polynomial loss is harmless. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement

open MeasureTheory High Cylinder.Cuts
open Stiffness.Cut.Random

variable {L b d : ℕ+} {r a z X l t : ℝ}
  {A B : Finset (Torus L b d)} {i j : Torus L b d}
  {ξ : Torus L b d → ℝ} {W : Finset (Torus L b d) → ℝ}

theorem Confined.complement (hc : Confined l A) (hl : 2 ≤ l) (hz : z ≤ l/8) :
    (Fintype.card (Torus L b d):ℝ) - l^3 ≤ ((cut A z 0).card : ℝ) := by
  obtain ⟨i,hi⟩ := hc
  have hs : (cut A z 0)ᶜ ⊆ disk (l/4) i := by
    intro x hx
    have he := Finset.mem_compl.mp hx
    rw [mem_plain] at he
    push Not at he
    obtain ⟨u,hu,hg⟩ := he
    exact mem_disk.mpr ((gap_triangle i u x).trans
      (by linarith only [mem_disk.mp (hi hu),hg,hz]))
  have hV : (((cut A z 0)ᶜ).card : ℝ) ≤ l^3 := by
    refine (Nat.cast_le.mpr (Finset.card_le_card hs)).trans
      ((disk_le i (by linarith only [hl])).trans (pow_le_pow_left₀ ?_ ?_ _)) <;>
      linarith only [hl]
  rw [Finset.card_compl,Nat.cast_sub (Finset.card_le_univ _)] at hV
  linarith only [hV]

theorem Confined.integral_count (hc : Confined l A) (hl : 2 ≤ l)
    (ht : t ≤ l/8) (ht' : 0 < t) (hr : r^2 ≤ t/8) :
    (∫ z in Set.Ioc (t/4) (t/2), count A r z) ≤ 6 * r ^ 2 * l^3 := by
  let m := (Fintype.card (Torus L b d):ℝ) - l^3
  let F (z : ℝ) := max m ((cut A (z + 3 * r ^ 2) 0).card : ℝ)
  have hm : Measurable F := measurable_const.max (measurable_plain A (measurable_id.add_const _))
  have h0 (z : ℝ) : m ≤ F z := le_max_left _ _
  have h1 (z : ℝ) : F z ≤ m + l^3 := by
    have : 0 ≤ l := by linarith only [hl]
    refine max_le (le_add_of_nonneg_right (by positivity)) ?_
    unfold m
    rw [sub_add_cancel]
    exact Nat.cast_le.mpr (Finset.card_le_univ _)
  have he (z : ℝ) (hz : z ≤ t/2) : F z = ((cut A (z + 3 * r ^ 2) 0).card : ℝ) :=
    max_eq_right (hc.complement hl (by linarith only [ht,hr,hz,ht']))
  have h := integral_lower_le hm h0 h1 (show 0 ≤ 6*r^2 by positivity) (t/4) (t/2)
  rw [intervalIntegral.integral_of_le (by linarith only [ht'])] at h
  refine le_trans (le_of_eq ?_) h
  refine setIntegral_congr_fun measurableSet_Ioc fun z hz => ?_
  obtain ⟨_,hz⟩ := hz
  rw [he _ (sub_le_self _ (by positivity) |>.trans hz),he z hz,
    show z - 6*r^2 + 3*r^2 = z - 3*r^2 by ring]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement
end
