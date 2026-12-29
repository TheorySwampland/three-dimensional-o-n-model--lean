module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Count.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Count.Center.Result

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Window.Point

import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Drop.Result
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bound the mass avoiding a finite recorded plane at two fixed
heights, with the observation box chosen before the Gibbs volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return

open Filter Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open NonGaussian (betaChi twoPoint)
open NonGaussian.Threshold (axial axial_pos twoPoint_le_axial_of_norm)
open Equator.Arm.Opening.Guard
open Equator.Window.Bridge (miss)
open Stress.Fixed.Construction.Displacement
open scoped Classical ENNReal Topology

variable {ν : MeasureTheory.ProbabilityMeasure (SpinConfiguration 2)}
  {U V : Finset Site} {o p : Site} {z z' : ℤ} {r s h : ℕ} {C κ : ℝ}

theorem separated_fixed (hν : IsFreeBoundaryState betaChi ν) (hC : 0 < C) (_hκ : 0 < κ)
    (hdecay : ∀ (x y : Site) (z : ℤ) (r s : ℕ),
      z < x 0 → y 0 ≤ z → 1 ≤ r → 1 ≤ s → (s:ℝ) ≤ ‖x-y‖ → ∀ ε > (0:ℝ),
      ∀ᶠ N : ℕ in atTop, ∀ a b : ↥(box N), a.val = x → b.val = y →
        (mass z r a b).toReal ≤ C * ((r:ℝ)/s)^κ * twoPoint ν (y-x) + ε)
    (hz : 0 < z) (hz' : 0 < z')
    (hU : U ⊆ move o (box r)) (hV : V ⊆ move o (box r))
    (hu : ∀ x ∈ U, x 0 = z) (hv : ∀ y ∈ V, y 0 = -z')
    (hs : 1 ≤ s) (hh : 1 ≤ h) (hsep : ∀ x ∈ U, ∀ y ∈ V, (s:ℝ) ≤ ‖y-x‖)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ᶠ Λ : Finset Site in atTop,
      (∑ x ∈ U, ∑ y ∈ V, twoPoint ν (y - x) * miss ν (record p h (box M)) x y Λ) ≤
        (↑((4 * r + 1)^2 : ℕ) : ℝ) * ((↑((2 * h + 1)^2 : ℕ) : ℝ) *
          (C * ((↑(2*h:ℕ):ℝ)/s)^κ * axial ν s)) + ε := by
  let S := slice (2*r) (-(z+z'))
  let X (d : Site) := U.filter fun x => x+d ∈ V
  let B := C * ((↑(2*h:ℕ):ℝ)/s)^κ * axial ν s
  let H : ℝ := ↑((2*h+1)^2:ℕ)
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg (by positivity) _)) (axial_pos hν _).le
  have hH : 0 ≤ H := by unfold H; positivity
  let e := ε / (2*((S.card:ℝ)*H+1))
  have hden : 0 < (S.card:ℝ)*H+1 := by positivity
  have he : 0 < e := div_pos hε (mul_pos (by norm_num) hden)
  have hbudget : (S.card:ℝ)*H*e ≤ ε/2 := by
    calc
      _ ≤ ((S.card:ℝ)*H+1)*e := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) he.le
      _ = _ := by dsimp only [e]; field_simp [hden.ne']
  have hmass : ∀ᶠ m : ℕ in atTop, ∀ d ∈ S, (X d).Nonempty →
      ∀ (h0 : (0:Site) ∈ box m) (b : ↥(box m)), b.val = d →
        mass (-z) (2*h) ⟨0,h0⟩ b ≤ ENNReal.ofReal (B+e) := by
    apply (eventually_all_finset S).mpr
    intro d hd
    by_cases hX : (X d).Nonempty
    · obtain ⟨x,hx⟩ := hX
      have hdist : (s:ℝ) ≤ ‖d‖ := by
        simpa only [add_sub_cancel_left] using hsep x (mem_filter.mp hx).1 (x+d) (mem_filter.mp hx).2
      have hdz := (mem_filter.mp hd).2
      have hneg : -z < (0:Site) 0 := by simpa using (neg_lt_zero.mpr hz)
      have hdside : d 0 ≤ -z := by omega
      have hstep := hdecay 0 d (-z) (2*h) s hneg hdside (by omega) hs
        (by simpa only [zero_sub,norm_neg] using hdist) e he
      filter_upwards [hstep] with m hm _ h0 b hb
      have hfinite : mass (-z) (2*h) ⟨0,h0⟩ b ≠ ⊤ := by
        rw [mass_tight]
        exact sample_ne_top _ _ _
      rw [← ENNReal.ofReal_toReal hfinite]
      apply ENNReal.ofReal_le_ofReal
      refine (hm ⟨0,h0⟩ b rfl hb).trans (add_le_add ?_ le_rfl)
      rw [sub_zero]
      exact mul_le_mul_of_nonneg_left (twoPoint_le_axial_of_norm hν hdist)
        (mul_nonneg hC.le (Real.rpow_nonneg (by positivity) _))
    · exact .of_forall fun _ hx => (hX hx).elim
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.mp hmass
  have htail : Tendsto (fun R => (U.card * V.card : ℝ) * (12 * axial ν R)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (((NonGaussian.Qualification.axial_tendsto_zero hν).const_mul
      (12 : ℝ)).const_mul (U.card * V.card : ℝ))
  obtain ⟨R,hR,hsmall⟩ := ((eventually_ge_atTop (max (2*r) m₀)).and
    (htail.eventually_le_const (half_pos hε))).exists
  have hr : 2*r ≤ R := (le_max_left ..).trans hR
  let m := r+R
  have hm : m₀ ≤ m := ((le_max_right ..).trans hR).trans (Nat.le_add_left ..)
  have h0 : (0:Site) ∈ box m := by
    rw [box_mem_iff]
    intro i
    rw [Pi.zero_apply]
    omega
  have hcard : (∑ d ∈ S, ((X d).card:ℝ)) = (U.card * V.card : ℝ) := by
    simpa only [X,S,sum_const,nsmul_eq_mul,mul_one] using (by_height hU hV hu hv (fun _ _ => (1:ℝ))).symm
  have hS : S.card ≤ (4*r+1)^2 := by
    have hl := height_card (X := S) (o := 0) (r := 2*r)
      (fun d hd => Hole.mem_cube.mpr (by simpa only [sub_zero] using (mem_filter.mp hd).1))
      (fun _ hd => (mem_filter.mp hd).2)
    rwa [show 2*(2*r)+1 = 4*r+1 by omega] at hl
  filter_upwards [eventually_subset_box (move o (box R))] with M hRM
  filter_upwards [Hole.exits hν hr hU hV,eventually_ge_atTop (move o (box (r+m)))] with Λ hE hΛ
  let J := record p h (box M)
  have hhole : missing J o R ⊆ move p (box h) := by
    intro x hx
    obtain ⟨hxR,hxz,hxJ⟩ := mem_filter.mp hx
    by_contra hxh
    exact hxJ (mem_filter.mpr ⟨hRM hxR,hxz,hxh⟩)
  have hdiam : ∀ u ∈ missing J o R, ∀ v ∈ missing J o R, u-v ∈ box (2*h) := by
    intro u hum v hvm
    simpa only [sub_sub_sub_cancel_right,two_mul] using
      Hole.box_sub (Hole.mem_cube.mp (hhole hum)) (Hole.mem_cube.mp (hhole hvm))
  have hmissing : ((missing J o R).card:ℝ) ≤ H :=
    Nat.cast_le.mpr (height_card hhole (fun x hx => (mem_filter.mp hx).2.1))
  simp_rw [mul_comm (twoPoint ν _)]
  rw [by_height hU hV hu hv]
  simp only [add_sub_cancel_left]
  change (∑ d ∈ S, ∑ x ∈ X d, miss ν J x (x+d) Λ * twoPoint ν d) ≤
    (↑((4*r+1)^2:ℕ):ℝ)*(H*B)+ε
  calc
    _ ≤ ∑ d ∈ S, (H*(B+e) + (X d).card*(12*axial ν R)) := by
      refine sum_le_sum fun d hd => ?_
      by_cases hX : (X d).Nonempty
      · obtain ⟨hdR,hdz⟩ := mem_filter.mp hd
        let b : ↥(box m) := ⟨d,Hole.box_grow (by unfold m; omega) hdR⟩
        have hrow := row hν hz (X := X d) (fun x hx => hu x (mem_filter.mp hx).1)
          b h0 (by change z+d 0 < 0; omega)
          (fun x hx => Hole.fits hr (hU (mem_filter.mp hx).1) hΛ)
          (fun x hx => hE x (mem_filter.mp hx).1 _ (mem_filter.mp hx).2)
          hdiam (add_nonneg hB he.le) (hm₀ m hm d hd hX h0 b rfl)
        exact hrow.trans (add_le_add (mul_le_mul_of_nonneg_right hmissing (add_nonneg hB he.le)) le_rfl)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hX,sum_empty,card_empty,Nat.cast_zero,zero_mul,add_zero]
        exact mul_nonneg hH (add_nonneg hB he.le)
    _ = S.card*(H*B) + (S.card*H*e + (U.card*V.card:ℝ)*(12*axial ν R)) := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul,hcard]
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS) (mul_nonneg hH hB))
      (by linarith only [hbudget,hsmall])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return
end
