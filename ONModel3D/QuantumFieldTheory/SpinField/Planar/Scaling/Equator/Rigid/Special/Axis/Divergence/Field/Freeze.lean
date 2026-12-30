module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical.Width
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Scale
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical.Width
import Mathlib.Tactic.Linarith

/-! The mirror norm of the lattice divergence at any distance may be computed
with a small fixed width. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Grid
open Selection.Observation.Estimate.Discrete
open Selection.Observation.Estimate.Discrete.Change
open Displacement
open scoped Topology

variable {ν : Grid.Law} {k : ℕ} {W : Grid.Window} {Y : Grid.Marks} {A C γ c H b α κ : ℝ}

theorem freeze_far (hν : IsFreeBoundaryState betaChi ν)
    (hk : 4 ≤ (k:ℝ)) (hA : 0 ≤ A) (hp : Parameters α κ)
    (hU : Uniform ν (Net.reading W ν Y k) A C γ c H b)
    (hr : VaryRoot ν (Net.reading W ν Y k) α κ A C γ c H b) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ B : ℝ, 0 < δ ∧ 0 < B ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop, ∀ j,
      |(n:ℝ)^4 * Shell.mirror ν (divergence (finest W ν Y k A α κ n) j) ⌊ρ*n⌋₊ -
        (n:ℝ)^4 * Shell.mirror ν (divergence (Net.reading W ν Y k ((n:ℝ)*ε) (depth A ε)) j) ⌊ρ*n⌋₊| ≤
          B * ε^δ + B * ε := by
  let s := min 1 ρ
  have hs : 0 < s := lt_min one_pos hρ
  have hs₁ : s ≤ 1 := min_le_left _ _
  have hsρ : s ≤ ρ := min_le_right _ _
  obtain ⟨δ,B,hδ,hB,hc⟩ := Pair.Width.mirror hν hk hA hp hU hr hs hs₁
  have ht := stepCost_pos
  let D := 12 * stepCost / s
  have hD : 0 < D := by unfold D; positivity
  refine ⟨δ,max B D,hδ,lt_max_of_lt_left hB,?_⟩
  filter_upwards [hc,Pair.Width.support (W := W) (Y := Y) hν hk hA hp hs,
    Pair.Width.support_fixed (W := W) (Y := Y) hν hk hA hs,
    Pair.Physical.unsmooth hν W Y hk hA hs,Response.Coarse.positive] with ε he hx hy hz hε
  filter_upwards [he,hx,hy,hz] with n hn h₁ h₂ h₃ j
  let X := divergence (finest W ν Y k A α κ n) j
  let Z := divergence (atWidth (Net.reading W ν Y k) A n ε) j
  let R := divergence (Net.reading W ν Y k ((n:ℝ)*ε) (depth A ε)) j
  have hle : ⌊s*n⌋₊ ≤ ⌊ρ*n⌋₊ :=
    Nat.floor_le_floor (mul_le_mul_of_nonneg_right hsρ (Nat.cast_nonneg _))
  have hm := h₁ j
  have hm' := hn j
  rw [divergence_sub] at hm hm'
  have hXZ : InBox ν ⌊s*n⌋₊ (X - Z) := hm
  have hZ : InBox ν ⌊s*n⌋₊ Z := h₂ j
  have hR : InBox ν ⌊s*n⌋₊ R := (h₃ j).1
  have hXR : InBox ν ⌊s*n⌋₊ (X - R) := by
    have h := hXZ.add (hZ.sub hR)
    rwa [sub_add_sub_cancel] at h
  have h₄ : (n:ℝ)^4 * Shell.mirror ν (X - R) ⌊ρ*n⌋₊ ≤ B * ε^δ + D * ε := by
    refine (mul_le_mul_of_nonneg_left (Displacement.mirror_antitone hν hXR le_rfl hle) (by positivity)).trans ?_
    have h := Displacement.add_le hν hXZ (hZ.sub hR)
    rw [sub_add_sub_cancel] at h
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
    rw [mul_add]
    exact add_le_add hm' (h₃ j).2
  refine (Pair.Physical.mirror_gap hν (hXR.enlarge hle) (hR.enlarge hle)).trans (h₄.trans ?_)
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ D) (Real.rpow_nonneg hε.le _))
    (mul_le_mul_of_nonneg_right (le_max_right B D) hε.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field
end
