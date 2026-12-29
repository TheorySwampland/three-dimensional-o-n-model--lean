module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Profiles

/-! Once the strips and the endpoint cubes have been removed, each
coordinate stays a positive distance from both cutting planes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Shell

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open PhaseDiagram.XY (freeState)
open scoped Topology

variable {D S J I : Finset Site} {E : Set Site} {Z : Reading}
    {n m v w : ℕ} {C ε : ℝ}

open PhaseDiagram.Pressure (box_mem_iff)

variable {x : Site}

theorem clear_after (hw : 4*w ≤ v) (hv : v < n) (hx : x ∈ surface n)
    (hs : ∀ p, ¬ Strip n w v p x) (he : ∀ c, ¬ End n v c x) :
    Clear n w x := by
  obtain ⟨h₀,i,hi⟩ := on_surface hx
  intro k
  by_contra hk
  replace hk := le_of_not_gt hk
  have hik : i ≠ k := by
    rintro rfl
    rw [hi,abs_of_nonneg (by omega)] at hk
    omega
  obtain ⟨a,ha⟩ := choose_sign (x i) (4*(n:ℤ))
  obtain ⟨b,hb⟩ := choose_sign (x k) (3*(n:ℤ))
  rw [hi,sub_self,abs_zero,abs_eq_zero,sub_eq_zero] at ha
  refine hs (⟨(i,k),hik⟩,a,b) ⟨ha,hb.trans_le hk,?_⟩
  intro j hj hk'
  have hj₁ : j ≠ i := hj
  have hj₂ : j ≠ k := hk'
  by_contra hm
  have hm' : abs (|x j| - 3*(n:ℤ)) ≤ 2*(v:ℤ) ∨ abs (|x j| - 4*(n:ℤ)) ≤ 2*(v:ℤ) := by
    by_cases h : |x j| + 2*(v:ℤ) < 4*(n:ℤ)
    · exact .inl (le_of_not_gt fun hh => hm ⟨h,hh⟩)
    have hx' : |x j| ≤ 4*(n:ℤ) := by
      rw [abs_le]
      have := (box_mem_iff _ _).mp h₀ j
      omega
    right
    rw [abs_le]
    omega
  apply (not_exists.mpr he)
  apply tip_exists
  intro r
  have h : r = i ∨ r = k ∨ r = j := by omega
  rcases h with rfl|rfl|rfl
  · right
    rw [hi,sub_self,abs_zero]
    omega
  · left
    omega
  exact hm'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Shell
end
