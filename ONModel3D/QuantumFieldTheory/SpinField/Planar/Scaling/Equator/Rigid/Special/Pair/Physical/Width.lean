module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical.Smooth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Width.Mirror

/-! Control both changes of the normalized mirror norm at the same radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Grid
open Selection.Observation.Estimate.Discrete
open Selection.Observation.Estimate.Discrete.Change
open Displacement
open scoped Topology

variable {ν : Grid.Law} {k n L : ℕ} {W : Grid.Window} {Y : Grid.Marks}
    {A C γ c H p α κ ρ t v ε δ G T τ : ℝ}

private theorem mirror_gap {X Y : Observable} (hν : IsFreeBoundaryState betaChi ν)
    (hd : InBox ν L (X - Y)) (hy : InBox ν L Y) :
    |(n:ℝ)^4 * Shell.mirror ν X L - (n:ℝ)^4 * Shell.mirror ν Y L| ≤
      (n:ℝ)^4 * Shell.mirror ν (X - Y) L := by
  rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^4)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hx : InBox ν L X := by simpa only [sub_add_cancel] using hd.add hy
  have h₁ := Displacement.add_le hν hd hy
  have h₂ := Displacement.sub_le hν hx hd
  rw [sub_add_cancel] at h₁
  rw [sub_sub_cancel] at h₂
  exact abs_sub_le_iff.mpr ⟨by linarith only [h₁],by linarith only [h₂]⟩

theorem freeze (hν : IsFreeBoundaryState betaChi ν)
    (hk : 4 ≤ (k:ℝ)) (hA : 0 ≤ A) (hp : Parameters α κ)
    (hU : Uniform ν (Net.reading W ν Y k) A C γ c H p)
    (hr : VaryRoot ν (Net.reading W ν Y k) α κ A C γ c H p)
    (hρ : 0 < ρ) (hu : ρ ≤ 1) :
    ∃ δ B : ℝ, 0 < δ ∧ 0 < B ∧
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop,
      let U := Net.reading W ν Y k
      ∀ j, |(n:ℝ)^4 * Shell.mirror ν
        (divergence (reading U (reportScale α κ) A n) j) ⌊ρ*n⌋₊ -
        (n:ℝ)^4 * Shell.mirror ν (divergence (U ((n:ℝ)*ε) (depth A ε)) j) ⌊ρ*n⌋₊| ≤
          B * ε^δ + B * ε := by
  obtain ⟨δ,B,hδ,hB,hc⟩ := Width.mirror hν hk hA hp hU hr hρ hu
  have ht := stepCost_pos
  let D := 12 * stepCost / ρ
  have hD : 0 < D := by unfold D; positivity
  refine ⟨δ,max B D,hδ,lt_max_of_lt_left hB,?_⟩
  filter_upwards [hc,Width.support (W := W) (Y := Y) hν hk hA hp hρ,
    Width.support_fixed (W := W) (Y := Y) hν hk hA hρ,
    unsmooth hν W Y hk hA hρ,Response.Coarse.positive] with ε he hx hy hz hε
  filter_upwards [he,hx,hy,hz] with n hn h₁ h₂ h₃
  intro U j
  let X := divergence (reading U (reportScale α κ) A n) j
  let Z := divergence (atWidth U A n ε) j
  let R := divergence (U ((n:ℝ)*ε) (depth A ε)) j
  let F := fun X => (n:ℝ)^4 * Shell.mirror ν X ⌊ρ*n⌋₊
  have hm := h₁ j
  have hm' := hn j
  rw [divergence_sub] at hm hm'
  have hz' : InBox ν ⌊ρ*n⌋₊ Z := h₂ j
  have hr' : InBox ν ⌊ρ*n⌋₊ R := (h₃ j).1
  refine (abs_sub_le (F X) (F Z) (F R)).trans (add_le_add ?_ ?_)
  · exact ((mirror_gap hν hm hz').trans hm').trans
      (mul_le_mul_of_nonneg_right (le_max_left _ D) (by positivity))
  · exact ((mirror_gap hν (hz'.sub hr') hr').trans (h₃ j).2).trans
      (mul_le_mul_of_nonneg_right (le_max_right B D) hε.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical
end
