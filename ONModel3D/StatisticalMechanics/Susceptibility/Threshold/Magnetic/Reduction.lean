module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Definition
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Growth
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Enlarge
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Induction.Sparse
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Approximation.Test
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Path

/-! A magnetic polynomial and its residual use different initial cubes.
After the update at radius 17r the gap in the residual term is smaller,
so the same induction constant applies to it. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic

open Filter MeasureTheory QuantumFieldTheory.SpinField
open Planar.Scaling.Thermal
open Planar.Stress.Fixed.Shell (mirror)

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)} [NonGaussian.IsBoundaryPhase β]

private theorem scale {η A C : ℝ} {r s K : ℕ}
    (hν : Detect.Row β ν) (hg : Direction.Growth ν C) (hK : 0 < K) (hr : 0 < r)
    (hη : 0 < η) (hA : 0 < A) :
    A * Direction.weight ν true (K*r) s * (η / (2 * (C * (K:ℝ)^(7/4:ℝ)))) ≤
      A * Direction.weight ν true r s * η / 2 := by
  have hc := hg.pos
  have hk : 0 < (K:ℝ) := Nat.cast_pos.mpr hK
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hg.enlarge hν.free true hK hr s) hA.le)
    (by positivity)).trans_eq ?_
  field_simp

theorem resolves_of_spread (hν : Detect.Row β ν) (ha : Determinant.AxialPower β)
    (hs : Spread β ν) (hd : Detection β ν) : Resolves β ν := by
  obtain ⟨C,hg⟩ := Direction.growth hν.free ha
  have hc := hg.pos
  intro η hη
  let δ (K : ℕ) := η / (2 * (C * (K:ℝ)^(7/4:ℝ)))
  have hδ (K : ℕ) (hK : 0 < K) : 0 < δ K := by unfold δ; positivity
  obtain ⟨n,hn⟩ := hs (δ 17) (hδ 17 (by decide))
  obtain ⟨k,U,hk⟩ := hd n (δ 4) (hδ 4 (by decide))
  have hl : Tendsto (fun r : ℕ => 4*r) atTop atTop :=
    tendsto_atTop_mono (fun r => Nat.le_mul_of_pos_left r (by decide : 0 < 4)) tendsto_id
  refine ⟨max (4*k) 17,U,?_⟩
  filter_upwards [hn,hl.eventually hk,eventually_gt_atTop 0]
    with r hrn hrk hr s hrs A hA hU he X hX hb
  have h₁ := (Nat.mul_le_mul_right r (le_max_left (4*k) 17)).trans hrs
  have h₂ := (Nat.mul_le_mul_right r (le_max_right (4*k) 17)).trans hrs
  obtain ⟨Y,hf,hy,hy'⟩ := hrn X hX hb
  have h₃ : Earlier β ν A (4*r) s := fun t l ht ht' htl hl =>
    he t l (by omega) ht' htl (by omega)
  have h₄ := hrk s (by rw [← mul_assoc,mul_comm k 4]; exact h₁) A hA hU h₃ Y hf hy
  have hpoly := h₄.trans (scale hν hg (by decide : 0 < 4) hr hη hA)
  have ht : Test (17*r) (X-Y) :=
    (hX.enlarge (by omega : r ≤ 17*r)).sub (hy.enlarge (by omega))
  have h₅ := he (17*r) s (by omega) (by omega) h₂ (by omega) _ _
    (ht.wall β (by omega)) (hδ 17 (by decide)) hy'
  rw [Detect.Displacement.Report.mirror_wall hν ht.base.bounded ht.base.support (by omega) h₂] at h₅
  have herr := h₅.trans (scale hν hg (by decide : 0 < 17) hr hη hA)
  have htri := Detect.Displacement.add_le hν ((ht.base.local ν).enlarge h₂)
    ((hy.base.local ν).enlarge (by omega : 3*(4*r) ≤ s))
  rw [sub_add_cancel] at htri
  exact htri.trans ((add_le_add herr hpoly).trans_eq (add_halves _))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic
