module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Word.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Word.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Word.Loss
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Seam.Scale

/-! # Bounds for the low-energy magnetic measurements -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Angular

open Filter Set
open scoped Topology

open QFTInfra.Foundation
open Grid (Law)
open Shear (projection Gap Regular gamma)
open Real (exp)
open scoped InnerProductSpace ComplexConjugate CStarAlgebra

variable {ν : Law} {R A B N γ η b : ℝ} {t j k : Fin 3} {n : ℕ}

open NonGaussian (betaChi)

theorem vertical_gap {u v w : ℂ} (hu : 0 ≤ u.re)
    (hv : v.im = 0) (hw : w.im = 0) (hg : γ*η/4 ≤ u.re) (b : ℝ) :
    Cone.Gap γ η (b * Complex.I) u v w := by
  constructor
  · simpa [Cone.time, Cone.space, hv] using (div_nonneg hu (by norm_num : (0:ℝ)≤2))
  · simpa [Cone.time, hw] using
      (show 0 ≤ u.re * exp (-|b|) / 16 by positivity)
  · simpa [Cone.time] using hg

namespace Frame

variable (P : Frame ν R A t j) {p : List Letter}

theorem reading_le (hν : IsFreeBoundaryState betaChi ν) (hA : 0 < A)
    (hr : Cone.Range 3 R (γ/2) (η/2) (b * Complex.I)) (hp : Ordered t j γ η p) :
    ‖P.reading b p‖ ≤ Cone.leg A (γ/2) (η/2) b ^ p.length := by
  have hh : 0 ≤ γ := by linarith only [hr.hγ]
  have he := P.magnetic.chain_le hν hA P.cut hr (Prod.fst : Letter → Fin 2)
    (t := fun a c => (embed c.2 t) - (embed a.2 t))
    (x := fun a c => (embed c.2 j) - (embed a.2 j))
    (y := fun a c => (embed c.2 P.third) - (embed a.2 P.third))
    (p := p) (hp.imp (by
      intro a c h
      apply vertical_gap
      · simpa [embed] using sub_nonneg.mpr h.time.le
      · simp [embed]
      · simp [embed]
      simp only [embed, Complex.sub_re, Complex.ofReal_re]
      linarith only [h.gap hh, h.time]))
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_one, mul_zero, add_zero] at he
  exact he

theorem reading_crude (hR : 0 < R)
    (hb : 3 * R ^ (-(1/2:ℝ)) * exp (2*|b|) ≤ 1/16)
    (hp : Ordered t j γ η p) :
    ‖P.reading b p‖ ≤ magneticUnit ν R ^ p.length := by
  by_cases hz : p = []
  · subst p
    simpa [reading, product, operator] using (P.vac_le 1).trans ContinuousLinearMap.norm_id_le
  refine (P.vac_le _).trans (chain_norm (A := P.insert ∘ Prod.fst) (T := P.forward b)
    hz (magneticUnit_nonneg ν hR.le) (fun _ _ => P.insert_le hR.le _) (hp.imp ?_))
  intro a c h
  have hu : 0 ≤ (embed c.2 t - embed a.2 t).re := by
    simpa [embed] using sub_nonneg.mpr h.time.le
  have hg := vertical_gap (γ := 0) (η := 0) hu (v := embed c.2 j - embed a.2 j)
    (w := embed c.2 P.third - embed a.2 P.third) (by simp [embed]) (by simp [embed])
    (by simpa only [zero_mul, zero_div] using hu) b
  exact P.D.norm_transfer_le P.π (by norm_num) hR hg.space (by simpa using hb) hg.last

end Frame

theorem thin_leg (hN : 2000 ≤ N) (hr : exp (N^200) ≤ R)
    (hη : 0 < η) (ht : η ≤ 2 * cutoff R) :
    η^16 * R ^ (3/2:ℝ) ≤ 1 := by
  have h : 1 ≤ N := by linarith only [hN]
  have hp := (Real.exp_pos _).trans_le hr
  have he := (Real.le_log_iff_exp_le hp).mpr hr
  have hcut := cutoff_pos hp
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hη.le ht 16) (by positivity :
    0 ≤ R ^ (3/2:ℝ))).trans ?_
  rw [← Real.exp_zero, ← Real.log_le_iff_le_exp (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_rpow hp, Real.log_pow,
    Real.log_mul (by positivity) hcut.ne', cutoff, Real.log_rpow hp]
  push_cast
  linarith only [hN, he, le_self_pow₀ h (by decide : (200:ℕ) ≠ 0),
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

variable {d : ℕ}

theorem thin_signal (P : Frames ν R A) (hν : IsFreeBoundaryState betaChi ν)
    (hN : 2000 ≤ N) (hr : exp (N^200) ≤ R) (hb : |b| ≤ N^16)
    (l : Fin (2*d) → Fin 2) {x : Config 2 (2*d)}
    (hx : Test N t j x η) (ht : η ≤ 2 * cutoff R) :
    ‖weighted (signal P) d t j l x b η‖ ≤ 1 := by
  have hp := (Real.exp_pos _).trans_le hr
  have hr' := (Real.one_le_exp_iff.mpr (by positivity : 0 ≤ N^200)).trans hr
  have hc := Cone.correction (N := N) (by linarith only [hN]) hr
    (show |b| ≤ 4 * N^16 by linarith only [hb, abs_nonneg b])
  have he := (P t j hx.axis).reading_crude hp hc
    (ordered_of_gap hx.gap hx.regular (margin_pos hN) hx.pos l)
  rw [length_ordered] at he
  rw [norm_weighted P hx.axis l x b hx.pos, weight_eq, pow_mul]
  have hη := hx.pos
  refine (mul_le_mul_of_nonneg_left (he.trans (pow_le_pow_left₀
    (magneticUnit_nonneg ν hp.le) (Cone.magneticUnit_le hν hr') _)) (by positivity :
    0 ≤ (η^16)^(2*d))).trans ?_
  rw [← mul_pow]
  exact pow_le_one₀ (by positivity) (thin_leg hN hr hx.pos ht)

theorem thick_signal (P : Frames ν R A) (hν : IsFreeBoundaryState betaChi ν)
    (hN : 2000 ≤ N) (hr : exp (N^200) ≤ R) (hA : 0 < A) (ha : A ≤ N)
    (hb : |b| ≤ N^16) (l : Fin (2*d) → Fin 2) {x : Config 2 (2*d)}
    (hx : Test N t j x η) (ht : cutoff R ≤ η) :
    ‖weighted (signal P) d t j l x b η‖ ≤ exp (((2*d:ℕ):ℝ) * (241*N + 3*|b|/2)) := by
  have hz := (Seam.coordinate_range hN hr ht hx.unit).2 (b * Complex.I) (by
    simpa using (show |b| ≤ 4*N^16 by linarith only [hb, abs_nonneg b]))
  have he := (P t j hx.axis).reading_le hν hA hz
    (ordered_of_gap hx.gap hx.regular (margin_pos hN) hx.pos l)
  rw [length_ordered] at he
  rw [norm_weighted P hx.axis l x b hx.pos, weight_eq]
  have hη := hx.pos
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans
    (leg_power hN hA ha hx.pos hx.unit b _)

theorem signal_le (P : Frames ν R A) (hν : IsFreeBoundaryState betaChi ν)
    (hN : 2000 ≤ N) (hr : exp (N^200) ≤ R) (hA : 0 < A) (ha : A ≤ N)
    (hb : |b| ≤ N^16) (l : Fin (2*d) → Fin 2) {x : Config 2 (2*d)}
    (hx : Test N t j x η) :
    ‖weighted (signal P) d t j l x b η‖ ≤ exp (((2*d:ℕ):ℝ) * (241*N + 3*|b|/2)) := by
  rcases le_total (cutoff R) η with hh | hh
  · exact thick_signal P hν hN hr hA ha hb l hx hh
  have hη := hx.pos
  have h := hA.trans_le ha
  exact (thin_signal P hν hN hr hb l hx (by linarith only [hh,hη])).trans
    (Real.one_le_exp_iff.mpr (by positivity))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Angular
end
