module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Word.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Turn.Cone.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Row
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Discrete
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis

/-! Point functions as words and their analytic continuation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Rotation.Spectrum

open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Rotation Stress.Fixed.Construction.Mesh.Rotation.Spectrum

section

variable {β : ℝ}

open Critical NonGaussian MeasureTheory Filter
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology InnerProductSpace ComplexConjugate

open QFTInfra.LatticeMaximalCorrelation renaming translate → moveSpin

namespace Layer
open Stress.Fixed.Construction.Mesh.Rotation.Spectrum.Layer

variable {ν : Grid.Law} {t : Fin 3} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable (L : Layer ν t H)

private theorem build (a : Letter) (xs : List Letter)
    (hs : (a :: xs).Pairwise fun b c => b.2 t < c.2 t) :
    ∃ w : HalfWord t, L.word (a :: xs) L.vac = L.V w ∧
      ∀ σ, w.read σ = evaluate (a :: xs) (moveSpin (-a.2) σ) := by
  induction xs generalizing a with
  | nil =>
    refine ⟨(HalfWord.empty t).insert a.1, ?_, ?_⟩
    · rw [Layer.word, vac, L.insert]
    · intro σ
      rw [HalfWord.read_insert, HalfWord.read_empty, evaluate_cons, evaluate_nil]
      simp [moveSpin]
  | cons b zs ih =>
    obtain ⟨hab, hz⟩ := List.pairwise_cons.mp hs
    obtain ⟨w, hw, hv⟩ := ih b hz
    let d := b.2 - a.2
    have hd : 0 ≤ d t := sub_nonneg.mpr (hab b List.mem_cons_self).le
    refine ⟨(w.shift d hd).insert a.1, ?_, ?_⟩
    · rw [Layer.word, mul_apply_eq_comp, mul_apply_eq_comp, hw, L.step_apply d hd, L.insert]
    · intro σ
      have he : moveSpin (-b.2) (moveSpin d σ) = moveSpin (-a.2) σ := by
        funext v
        change σ (d + (-b.2 + v)) = σ (-a.2 + v)
        congr 1
        unfold d
        abel
      rw [HalfWord.read_insert, HalfWord.read_shift, hv, he,
        evaluate_cons a, show moveSpin (-a.2) σ a.2 = σ 0 by simp [moveSpin]]

theorem word_moment (hν : Row β ν)
    (xs : List Letter) (hs : xs.Pairwise fun a b => a.2 t < b.2 t) :
    ⟪L.vac, L.word xs L.vac⟫_ℂ = (∫ σ, evaluate xs σ ∂ν.toMeasure : ℝ) := by
  cases xs with
  | nil =>
    rw [Layer.word, one_apply_eq_self, vac, L.pair, Spectrum.kernel]
    simp
  | cons a ys =>
    obtain ⟨w, he, hv⟩ := (Layer.build L) a ys hs
    have hm := hν.reflected.stationary (-a.2)
    have hg := integral_map hm.aemeasurable (evaluate_continuous (a :: ys)).aestronglyMeasurable
    rw [hm.map_eq] at hg
    rw [he, vac, L.pair, Spectrum.kernel, hg]
    simp only [HalfWord.read_empty, one_mul, hv]

end Layer

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Rotation.Spectrum
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Rotation

open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Rotation

section

variable {β : ℝ}

open Filter Set Metric
open scoped Topology

namespace Harmonic
open Stress.Fixed.Construction.Mesh.Rotation.Harmonic

open Grid (Law)
open QFTInfra.Foundation
open NonGaussian (betaChi)
open Shear (Gap Good Curves GoodBound rotate gamma)

variable {ν : Grid.Law} {N R C : ℝ} {m : ℕ} {U : ℕ → Family} {L : ℕ → ℝ → ℝ}

private theorem order_le {d : ℕ} (hm : (m : ℝ) ≤ 2*N) (hd : 2*d < m) : (d : ℝ) ≤ N := by
  have h : 2 * (d : ℝ) ≤ m := by exact_mod_cast hd.le
  linarith only [h,hm]

theorem Readings.good (hr : Readings ν R N U) (hν : Row β ν)
    (hN : 2000 ≤ N) (hm : (m : ℝ) ≤ 2*N) (hC : 0 ≤ C)
    (hl : DoubleConvex L N C) (hc : Comparison U L N C) (hp : Ceiling N (5*C) m) :
    Shear.GoodBound ν R N m := by
  intro n hn t j h θ l x hx hg
  rcases Nat.even_or_odd' n with ⟨d, rfl | rfl⟩
  · by_cases hz : d = 0
    · subst d
      simp [pointMoment, Critical.spinMoment, (Real.exp_pos _).le]
    have hd := Nat.one_le_iff_ne_zero.mpr hz
    have hd' := order_le hm hn
    obtain ⟨a, ha, hf⟩ := hr d hd hd' t j h l x hx hg
    have hh := hp _ (discrete N U) (hc.doubleConvex hl hC) d hd hn
    have hu := hf.close hN (hc.at_height hl hC (by linarith only [hN]) hd' hh ha) θ 0
    rwa [rotate_zero h] at hu
  · have ho := Critical.Rotation.spinMoment_odd (hν.signed).2.1
      (show Odd (2*d+1) from ⟨d, rfl⟩) l
    simp only [pointMoment, ho, mul_zero, sub_self, abs_zero]
    exact (Real.exp_pos _).le

/-- The propagation theorem keeps one fixed constant in the exponent
and another in the two inequalities in magnetic order. -/
theorem of_angular (D : ℝ) : ∀ᶠ N : ℝ in atTop,
    ∀ (β : ℝ) (ν : Grid.Law) (R C : ℝ) (m : ℕ) (U : ℕ → Family) (L : ℕ → ℝ → ℝ),
      Row β ν → (m : ℝ) ≤ 2*N → 0 ≤ C →
      DoubleConvex L N C → Comparison U L N C → Readings ν R N U →
      Shear.Curves ν R N m D → Ceiling N (5*C) m → PlaneBound ν R N m := by
  filter_upwards [eventually_ge_atTop 2000, Shear.eventually_planeBound D]
    with N hN he β ν R C m U L hν hm hC hl hc hr hq hp
  exact he ν R m hm ((Readings.good hr) hν hN hm hC hl hc hp) hq

end Harmonic

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Rotation
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Rotation.Angular

open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Rotation Stress.Fixed.Construction.Mesh.Rotation.Angular

section

variable {β : ℝ}

open Filter Set
open scoped Topology

open QFTInfra.Foundation
open Grid (Law)
open Shear (projection Gap Regular gamma)
open Real (exp)
open scoped InnerProductSpace ComplexConjugate CStarAlgebra

variable {ν : Grid.Law} {R A B N γ η b : ℝ} {t j k : Fin 3} {n : ℕ}

open NonGaussian (betaChi)

namespace Frame
open Stress.Fixed.Construction.Mesh.Rotation.Angular.Frame

variable (P : Frame ν R A t j) {p : List Letter}

theorem reading_le (hν : Row β ν) (hA : 0 < A)
    (hr : Cone.Range 3 R (γ/2) (η/2) (b * Complex.I)) (hp : Ordered t j γ η p) :
    ‖P.reading b p‖ ≤ Cone.leg A (γ/2) (η/2) b ^ p.length := by
  have hh : 0 ≤ γ := by linarith only [hr.hγ]
  have he := (Cone.Magnetic.chain_le P.magnetic) hν hA P.cut hr (Prod.fst : Letter → Fin 2)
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

end Frame

variable {d : ℕ}

theorem thin_signal (P : Frames ν R A) (hν : Row β ν)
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

theorem thick_signal (P : Frames ν R A) (hν : Row β ν)
    (hN : 2000 ≤ N) (hr : exp (N^200) ≤ R) (hA : 0 < A) (ha : A ≤ N)
    (hb : |b| ≤ N^16) (l : Fin (2*d) → Fin 2) {x : Config 2 (2*d)}
    (hx : Test N t j x η) (ht : cutoff R ≤ η) :
    ‖weighted (signal P) d t j l x b η‖ ≤ exp (((2*d:ℕ):ℝ) * (241*N + 3*|b|/2)) := by
  have hz := (Seam.coordinate_range hN hr ht hx.unit).2 (b * Complex.I) (by
    simpa using (show |b| ≤ 4*N^16 by linarith only [hb, abs_nonneg b]))
  have he := (Frame.reading_le (P t j hx.axis)) hν hA hz
    (ordered_of_gap hx.gap hx.regular (margin_pos hN) hx.pos l)
  rw [length_ordered] at he
  rw [norm_weighted P hx.axis l x b hx.pos, weight_eq]
  have hη := hx.pos
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans
    (leg_power hN hA ha hx.pos hx.unit b _)

theorem signal_le (P : Frames ν R A) (hν : Row β ν)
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

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Rotation.Angular
end
