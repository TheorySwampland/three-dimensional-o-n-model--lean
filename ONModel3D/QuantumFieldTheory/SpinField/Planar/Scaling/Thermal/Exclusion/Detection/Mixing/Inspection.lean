module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Event

/-! From estimates for separated walls to the tests at successive
annuli. The first inspection only uses the mass bounds. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Inspection

open MeasureTheory StatisticalMechanics
open Stress.Fixed.Gap
open Mixing

variable (r : Inspection) {p : Wall.Pair} {A D : Finset Site} {ε : ℝ}

theorem mix (j : ℕ) (i : Fin 2) (hp : Between p A D)
    (ha : ∀ k < j, Arm.window (r.t k) (r.L k) ⊆ A)
    (hd : Disjoint (Arm.window (r.t j) (r.L j)) D)
    (h : Bound hp.pair ε) :
    r.Mix (source p) ε j i :=
  h.events (internal_past r j i ha) (internal_three _ _ _) hd

theorem mix_zero (i : Fin 2) (hε : 0 ≤ ε)
    (hl : 1 - ε/2 ≤ (source p).real Set.univ) (hu : (source p).real Set.univ ≤ 2) :
    r.Mix (source p) ε 0 i := by
  rw [Mix,past,Set.univ_inter]
  have hb : (source p).real (r.event 0 i) ≤ 2 :=
    (measureReal_mono (Set.subset_univ _)).trans hu
  linarith only [mul_le_mul_of_nonneg_right hl
    (measureReal_nonneg (μ := source p) (s := r.event 0 i)),mul_le_mul_of_nonneg_left hb hε]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Inspection
