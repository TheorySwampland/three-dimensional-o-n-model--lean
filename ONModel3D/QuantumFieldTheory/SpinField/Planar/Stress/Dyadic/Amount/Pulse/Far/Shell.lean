module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Far.Arm

/-! # The full shell detects a magnetic displacement -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Far

open MeasureTheory Filter ProbabilityTheory
open Critical NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open StatisticalMechanics.FixedCenter.Five
open scoped Topology

variable {ν : Grid.Law} {r s l : ℕ} {u : Site}

private theorem initial_weight {A D : ℝ} (hν : IsFreeBoundaryState betaChi ν)
    (hA : 0 < A) (hD : 0 < D) (h : Envelope ν A) (hs : 1 ≤ s) (hsr : s ≤ r)
    (hsl : (s:ℝ) ≤ D*l) (hl : 2*l ≤ s) (hu : u ∈ box l) (j : Fin 2) :
    (s:ℝ)^3 * prediction (field 0 j - field u j) s ≤ 2*A*D * l * price ν r := by
  refine (mul_le_mul_of_nonneg_left (h.initial hs hl hu j) (by positivity :
    0 ≤ (s:ℝ)^3)).trans ?_
  calc
    _ = 2*A * (s:ℝ) * price ν s := by rw [price_eq ν hs]; ring
    _ ≤ 2*A * (D*l) * price ν r := mul_le_mul
      (mul_le_mul_of_nonneg_left hsl (by positivity)) (price_mono hν hsr)
      (price_nonneg ν _) (by positivity)
    _ = _ := by ring

theorem depends_sub (j : Fin 2) (hu : u ∈ box l) :
    DependsOn (field 0 j - field u j) (box l : Set Site) := by
  intro σ τ h
  exact congrArg₂ (· - ·) (depends_field j (Displacement.origin_mem l) h) (depends_field j hu h)


/-- In the mirror-to-shell transfer the initial radius is either
a fixed large threshold or four times the displacement length. -/
theorem shell (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    {A : ℝ} (hA : 0 < A) (h : Envelope ν A) :
    ∃ B : ℝ, 0 < B ∧ ∀ r l : ℕ, 1 ≤ l → 32*l ≤ r → ∀ u ∈ box l, ∀ j : Fin 2,
      prediction (field 0 j - field u j) r ≤ B * unit ν r * ((l:ℝ)/r) := by
  obtain ⟨C,hC,htr⟩ := Shell.transfers hν ht (by norm_num : (0:ℝ) ≤ 3)
  obtain ⟨K,hK⟩ := eventually_atTop.mp (htr.and (eventually_ge_atTop 1))
  let D := 2 * (K:ℝ) + 8
  have hD : 0 < D := by unfold D; positivity
  have hz := slope_pos
  let B := max (2*A*D) (C * (2*A*D + slope))
  have hB : 0 < B := lt_max_of_lt_left (by positivity)
  refine ⟨B,hB,fun r l hl hrl u hu j => ?_⟩
  have hr : 1 ≤ r := by omega
  have hp : 0 < (r:ℝ) := by positivity
  have hd : D ≤ D * (l:ℝ) := le_mul_of_one_le_right hD.le (by exact_mod_cast hl)
  have hn : 0 ≤ price ν r := price_nonneg ν r
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (r:ℝ)^3)
  rw [show (r:ℝ)^3 * (B * unit ν r * ((l:ℝ)/r)) = B * l * price ν r by
    rw [price_eq ν hr]; field_simp]
  by_cases hr' : r < 2*K
  · have hrd : (r:ℝ) ≤ D * l := by
      apply le_trans _ hd
      have hm : (r:ℝ) < 2*K := by exact_mod_cast hr'
      unfold D
      linarith only [hm]
    exact (initial_weight hν hA hD h hr le_rfl hrd (by omega) hu j).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)) hn)
  let s := max K (4*l)
  have hs : 4*l ≤ s := le_max_right _ _
  have hs' : 2*s ≤ r := by unfold s; omega
  have hsd : (s:ℝ) ≤ D * l := by
    rw [show s = max K (4*l) from rfl,Nat.cast_max,Nat.cast_mul,Nat.cast_ofNat]
    apply max_le
    · apply le_trans _ hd
      unfold D
      linarith only [Nat.cast_nonneg (α := ℝ) K]
    · apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg l)
      unfold D
      linarith only [Nat.cast_nonneg (α := ℝ) K]
  have hi := initial_weight hν hA hD h (by omega : 1 ≤ s) (by omega : s ≤ r)
    hsd (by omega) hu j
  have hm (t : ℕ) (hts : 2*s ≤ t) (htr : t ≤ r) :
      (t:ℝ)^(3:ℝ) * Shell.mirror ν (field 0 j - field u j) t ≤ slope * l * price ν r := by
    rw [Real.rpow_ofNat]
    exact difference_mirror hν hu (by omega) (by omega) htr j
  have hb : IsBoundedObservable (field 0 j - field u j) :=
    (coordinate_bounded 0 j).sub (coordinate_bounded u j)
  have ht' := (hK s (le_max_left _ _)).1 r hs' _ hb
    (depends_sub j (Cut.box_subset (by omega : l ≤ s) hu)) _ (by positivity) hm
  rw [Real.rpow_ofNat,Real.rpow_ofNat] at ht'
  refine ht'.trans ((mul_le_mul_of_nonneg_left (add_le_add hi le_rfl) hC.le).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg l)) hn)
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Far
end
