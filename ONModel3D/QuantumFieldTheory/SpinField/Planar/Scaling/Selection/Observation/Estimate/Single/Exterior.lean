module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Exterior

/-! Cut out a cube smaller than the prescribed separation. The
exterior may be an arbitrary bounded measurable function. Its
expectation on the punctured law is uniform in the insertion. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single

open MeasureTheory Stress.Fixed Stress.Fixed.Construction
open Equator.Window.Ramp.Budget.Plan.Scale
open NonGaussian (betaChi)
open Thermal.Dose.Transport (magnet magnet_pos)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

variable {ν : State} {C D H U L α b B : ℝ} {l r R : ℕ} {X F : Observable}

theorem exterior (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ H > (0:ℝ), ∀ r : ℕ, 1 ≤ r →
      ∃ out, ExteriorWallBound ν out 0 r H := by
  obtain ⟨A,hA,ha⟩ := WallGate.heatedPinning ht
  refine ⟨A*A,mul_pos hA hA,fun r hr => ?_⟩
  have he := ha betaChi NonGaussian.Threshold.betaChi_pos.le le_rfl r hr
  obtain ⟨out,h,_⟩ := WallGate.exterior_bound hν hr hA hA he.1 he.2 0
  exact ⟨out,h⟩

theorem pairing {out : State} (hν : IsFreeBoundaryState betaChi ν) (hH : 0 < H)
    (hr : 1 ≤ r) (hR : 8*r ≤ R-1) (h : ExteriorWallBound ν out 0 r H)
    (hx : IsBoundedObservable X) (hs : DependsOn X (box r : Set Site))
    (hf : IsBoundedObservable F) (he : DependsOn F (box (R-1) : Set Site)ᶜ)
    (hb : ∀ σ, |F σ| ≤ B) :
    |∫ σ, X σ * F σ ∂ν.toMeasure| ≤ H * prediction X r * B := by
  have ht : DependsOn F {u | u - 0 ∉ box (8*r)} := by
    intro σ τ g
    apply he
    intro u hu
    exact g u (by simpa using (fun z => hu (Critical.Cut.box_subset hR z) : u ∉ box (8*r)))
  have hh (σ : SpinConfiguration 2) : moveSpin 0 σ = σ := by
    funext x
    simp [moveSpin]
  have hh' := h.estimate hν hr hx hs hf ht
  simp only [hh] at hh'
  refine hh'.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hH.le (prediction_nonneg _ _)))
  simpa using integral_mono (hf.integrable out).abs (integrable_const B) hb

theorem magnetic_price (a : Growth ν α C) (hl : 1 ≤ l) (hR : 1 ≤ R) :
    price ν α l R ≤ C * (magnet ν R / magnet ν l) * gain α l R := by
  refine mul_le_mul_of_nonneg_right ?_ (gain_pos α hl hR).le
  rw [← mul_div_assoc,div_le_div_iff₀ (leg_pos a.free l) (magnet_pos a.free hl)]
  refine (mul_le_mul (leg_le_magnet a hR) (magnet_le_leg a hl)
    (magnet_pos a.free hl).le (mul_nonneg (Real.sqrt_nonneg _)
      (magnet_pos a.free hR).le)).trans_eq ?_
  rw [mul_mul_mul_comm,Real.mul_self_sqrt a.constant_pos.le,mul_assoc]

theorem cut_price (a : Growth ν α C) (hl : 1 ≤ l) (hR : 16*l ≤ R) :
    price ν α l (R/16) ≤ C * 32 * (C * (magnet ν R / magnet ν l) * gain α l R) := by
  have hr : 1 ≤ R/16 := by omega
  have hr' : (R:ℝ)/((R/16:ℕ):ℝ) ≤ 32 :=
    (div_le_iff₀ (Nat.cast_pos.mpr hr)).mpr (by exact_mod_cast
      (show R ≤ 32*(R/16) by omega))
  have hC := a.constant_pos
  refine (price_shift a hl hr (Nat.div_le_self R 16)).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left hr' hC.le)
    (magnetic_price a hl (by omega)) (price_pos a.free α hl (by omega)).le (by positivity)

theorem of_uniform (a : Growth ν α C) (ht : Current.BoundedTwist)
    (hU : 0 < U) (hu : Uniform ν α U) : ∃ D : ℝ, 1 ≤ D ∧ Bound ν D α := by
  obtain ⟨H,hH,hh⟩ := exterior a.free ht
  let D := max 16 (max (Real.sqrt C * U) (H*U*C*32*C))
  have hD : 16 ≤ D := le_max_left ..
  have hD₁ : Real.sqrt C * U ≤ D := (le_max_left ..).trans (le_max_right ..)
  have hD₂ : H*U*C*32*C ≤ D := (le_max_right ..).trans (le_max_right ..)
  refine ⟨D, by linarith only [hD], fun l hl L hL X hx hf hs hw => ?_⟩
  obtain ⟨b,hb⟩ := hu l hl L hL X hx.colors hf hs hw
  refine ⟨b,?_,fun R hR i F hF he B hB => ?_⟩
  · rw [le_div_iff₀ (magnet_pos a.free hl)]
    refine (mul_le_mul_of_nonneg_left (magnet_le_leg a hl) (abs_nonneg _)).trans ?_
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (hb l le_rfl).1 (Real.sqrt_nonneg _)).trans
      ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right hD₁ hL))
  have hR' : 16*l ≤ R := by
    exact_mod_cast (mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg l)).trans hR
  have hr : l ≤ R/16 := by omega
  obtain ⟨out,ho⟩ := hh _ (hl.trans hr)
  have hi : IsBoundedObservable (spin i) := coordinate_bounded 0 i
  have hb' := (abs_nonneg _).trans (hB (Stress.Fixed.exterior (N := 2) 0))
  refine (pairing a.free hH (hl.trans hr) (by omega : 8*(R/16) ≤ R-1) ho
    ((hf i).sub (hi.smul b)) (spin_support (hs i) hr b i) hF he hB).trans ?_
  have hp := cut_price a hl hR'
  have hv := ((hb _ hr).2 i).trans (mul_le_mul_of_nonneg_left hp (mul_nonneg hU.le hL))
  have hq := (div_pos (magnet_pos a.free (by omega : 1 ≤ R)) (magnet_pos a.free hl)).le
  refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hv hH.le).trans ?_) hb'
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD₂ hL) hq)
      (gain_pos α hl (by omega : 1 ≤ R)).le)
  unfold gain
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single
