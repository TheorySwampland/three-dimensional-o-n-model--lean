module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Hole.Compare

/-! # Information between the panels in a finite free graph

The estimate has one term for the avoiding walks and one term that is
small for a large cutoff. Both are uniform in the shape of the record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Hole

open MeasureTheory Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi boxSum)
open NonGaussian.Threshold (betaChi_pos boxSum_pos)
open Window.Bridge
open Window.Ramp (Panel truth)
open Window.Ramp.White (labels)
open Stress.Fixed.Construction.Displacement

variable {Λ J U V : Finset Site} {o : Site} {r n : ℕ} {C ν D L H X c : ℝ}
    {μ : ProbabilityMeasure (SpinConfiguration 2)} {Y Y' : Panel}

/-- The first set lies above the layer and the second one below it. -/
structure Sides (o : Site) (r : ℕ) (c : ℝ) (U V : Finset Site) : Prop where
  left : U ⊆ move o (box r)
  right : V ⊆ move o (box r)
  above : ∀ x ∈ U, c * r ≤ (x 0 : ℝ)
  below : ∀ y ∈ V, (y 0 : ℝ) ≤ -(c * r)

theorem Sides.apart (s : Sides o r c U V) (hr : 1 ≤ r) (hc : 0 < c) : Disjoint U V := by
  refine disjoint_left.mpr fun x hx hy => ?_
  have hs : 0 < c * r := mul_pos hc (Nat.cast_pos.mpr hr)
  linarith only [s.above x hx,s.below x hy,hs]

theorem cube_grow {p q : ℕ} (h : p ≤ q) : move o (box p) ⊆ move o (box q) := fun _ hx =>
  in_cube.mpr ((in_cube.mp hx).trans (Nat.cast_le.mpr h))

theorem raw_split (hl : 1/2 ≤ ν) (hu : ν < 3/4) (s : Sides o r c U V)
    (hc : 0 < c) (hc' : c ≤ 1) (hJ : Flat J) (hh : 1 ≤ H) :
    (∑ x ∈ U, ∑ y ∈ V, General.raw μ Λ J ν H n r x y) ≤
      H^(n+1) * (∑ x ∈ U, ∑ y ∈ V, miss μ J x y Λ) + (U.card * V.card : ℝ) * (far c ν / H) := by
  have hz : 0 < H := zero_lt_one.trans_le hh
  have he : (U.card * V.card : ℝ) * (far c ν / H) = ∑ _x ∈ U, ∑ _y ∈ V, far c ν / H := by
    simp only [sum_const,nsmul_eq_mul]
    ring
  rw [he,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun y hy => ?_
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (kernel_far hl hu hc hc' hJ (s.above x hx) (s.below y hy)) hz.le)

/-- The noise unit X is free, up to a bound by the susceptibility of the cube. -/
theorem information (a : Calibration μ D C ν) (hL : 0 < L) (hx : 0 < X)
    (hX : boxSum μ r ≤ L * X) (s : Sides o r c U V)
    (hY : Y.Fits U L) (hY' : Y'.Fits V L) (hr : 1 ≤ r) (hc : 0 < c) (hc' : c ≤ 1)
    (hJ : Flat J) (hs : J ⊆ Λ) (hv : move o (box (20*r)) ⊆ Λ)
    (hh : 1 ≤ H) (hn : 1 ≤ (n:ℝ) * (Overlap.exponent ν-1)) :
    excess (XY.freeLaw betaChi Λ) X Y.read (truth J) Y'.read ≤
      General.factor C ν D (2*L^2) / ((r:ℝ)+1)^6 *
        (H^(n+1) * (∑ x ∈ U, ∑ y ∈ V, miss μ J x y Λ) +
          (U.card * V.card : ℝ) * (far c ν / H)) := by
  have hz := boxSum_pos a.free r
  have hU := s.left.trans (cube_grow (show r ≤ 7*r by omega))
  have hV := s.right.trans (cube_grow (show r ≤ 7*r by omega))
  have hi : move o (box (7*r)) ⊆ Λ := (cube_grow (by omega)).trans hv
  have l : Y.support ⊆ Λ := hY.1.trans (hU.trans hi)
  have u : Y'.support ⊆ Λ := hY'.1.trans (hV.trans hi)
  have hd : Disjoint Y.support Y'.support := ((s.apart hr hc).mono_left hY.1).mono_right hY'.1
  have h0 : ∀ j ∈ (∅ : Finset Window.Ramp.White.Tag), j.1 ∈ Λ := by simp
  have hf := (Layout.of_table ∅ X h0).excess_eq
    (Layout.of_panel Y X l) (Layout.of_panel Y' X u)
    XY.aligned betaChi_pos.le hs (disjoint_empty_left _) (disjoint_empty_left _) (tags_apart hd)
  rw [tags_read,tags_read,show labels J ∅ = truth J by simp [labels]] at hf
  change excess (volumeLaw betaChi Λ 0 XY.aligned) _ _ _ _ ≤ _
  rw [hf]
  have hm : 2 * (L / X) ≤ 2 * L^2 / boxSum μ r := by
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ((div_le_div_iff₀ hx hz).mpr ?_) (by norm_num)
    exact (mul_le_mul_of_nonneg_left hX hL.le).trans_eq (by ring)
  refine (split_bound (S := J) (U := U) (V := V) (o := o) (n := n) (H := H)
    (table ∅ X h0) (panel Y X l) (panel Y' X u) a
    (by positivity) (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
    (fun _ => Real.sqrt_nonneg _)
    (fun x => (table_price h0 hx ⟨by simp,fun _ => by simpa using hL.le⟩ x).trans hm)
    (fun x => (panel_price Y _ l hx hL.le hY x).trans hm)
    (fun x => (panel_price Y' _ u hx hL.le hY' x).trans hm)
    (fun i => hY.1 i.1.property) (fun i => hY'.1 i.1.property) hr hv hU hV hh hn).trans ?_
  exact mul_le_mul_of_nonneg_left
    (raw_split a.profile.lower a.profile.upper s hc hc' hJ hh)
    (div_nonneg (General.factor_nonneg a.profile.one) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Hole
end
