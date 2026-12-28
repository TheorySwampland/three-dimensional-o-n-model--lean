module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Seam.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Seam.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Seam.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Word.Price

/-! # Analytic tangential shear at fixed height -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Angular

open QFTInfra.Foundation
open NonGaussian (betaChi)
open Grid (Law)
open Shear (gamma slide)
open Real (exp)

variable {N A R η b : ℝ} {ν : Law} {t j k : Fin 3} {n d : ℕ}

/-- The tangential deformation leaves the ordered time gap unchanged.
The rotated direction uses at most one fourth of that gap. -/
theorem slide_gap {u : Point 2} {z : ℂ} (h : t ≠ j) (hk : k ≠ j)
    (hz : ‖z‖ < 4) (h₀ : 0 ≤ u t) (hu : gamma N * η ≤ u t) (b : ℝ) :
    let v := Seam.moved t j (((1/16:ℝ):ℂ)*z) u
    Cone.Gap (gamma N/2) (η/2) (b*Complex.I) (v t) (v j) (v k) := by
  have hm : |(1/16:ℝ) * z.im| ≤ 1/2 := by
    rw [abs_mul, abs_of_pos (by norm_num : 0 < (1/16:ℝ))]
    linarith only [Complex.abs_im_le_norm z,hz]
  dsimp only
  rw [Seam.moved_first h, Seam.moved_second, Seam.moved_other _ _ _ hk]
  constructor
  · simp only [Cone.space, Cone.time, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
      Complex.ofReal_zero, Complex.cos_zero, Complex.sin_zero, mul_one, mul_zero,
      sub_zero, add_zero, Complex.ofReal_re, Complex.add_im, zero_add,
      Complex.mul_im, zero_mul, abs_mul, abs_of_nonneg h₀]
    rw [abs_mul] at hm
    linarith only [mul_le_mul_of_nonneg_right hm h₀]
  · simp only [Cone.time, Complex.mul_I_re, Complex.ofReal_im, neg_zero, Complex.ofReal_zero,
      Complex.cos_zero, Complex.sin_zero, mul_one, mul_zero, add_zero, Complex.ofReal_re, abs_zero]
    positivity
  · simp only [Cone.time, Complex.mul_I_re, Complex.ofReal_im, neg_zero, Complex.ofReal_zero,
      Complex.cos_zero, Complex.sin_zero, mul_one, mul_zero, add_zero, Complex.ofReal_re]
    linarith only [h₀,hu]

def sliding (t j : Fin 3) (x : Config 2 n) (z : ℂ) (i : Fin n) : Position :=
  Seam.moved t j (((1/16:ℝ):ℂ)*z) (x i)

theorem sliding_holo (t j : Fin 3) (x : Config 2 n) (i : Fin n) :
    Differentiable ℂ (fun z => sliding t j x z i) :=
  (Seam.moved_holo t j (x i)).comp (differentiable_id.const_mul _)

theorem sliding_real (t j : Fin 3) (x : Config 2 n) (a : ℝ) :
    sliding t j x (a:ℂ) = embed ∘ (slide t j (1/16*a) ∘ x) := by
  funext i k
  rw [sliding, ← Complex.ofReal_mul, Seam.moved_real]
  rfl

theorem slide_order (h : t ≠ j) (x : Config 2 n) (a : ℝ) :
    axisOrder t (slide t j a ∘ x) = axisOrder t x := by
  simp only [axisOrder, Function.comp_apply, Shear.slide_first h]

def slideChart (P : Frames ν R A) (h : t ≠ j) (l : Fin (2*d) → Fin 2)
    (x : Config 2 (2*d)) (b η : ℝ) (z : ℂ) : ℂ :=
  (weight d η:ℂ) * (P t j h).sample l (sliding t j x z) (b*Complex.I)
    (List.ofFn (axisOrder t x))

theorem slideChart_holo (P : Frames ν R A) (h : t ≠ j) (l : Fin (2*d) → Fin 2)
    (x : Config 2 (2*d)) (b η : ℝ) :
    Differentiable ℂ (slideChart P h l x b η) :=
  ((P t j h).analytic l (x := sliding t j x) (z := fun _ => b*Complex.I)
    (fun i k => differentiable_pi.mp (sliding_holo t j x i) k)
    (differentiable_const _) (List.ofFn (axisOrder t x))).const_mul _

theorem slideChart_real (P : Frames ν R A) (h : t ≠ j) (l : Fin (2*d) → Fin 2)
    (x : Config 2 (2*d)) (b η a : ℝ) :
    slideChart P h l x b η a =
      weighted (signal P) d t j l (slide t j (1/16*a) ∘ x) b η := by
  rw [slideChart, weighted, signal_eq P h, ordered, slide_order h, Frame.reading_list, sliding_real]

theorem slideChart_le (P : Frames ν R A) (hν : IsFreeBoundaryState betaChi ν)
    (hn : 2000 ≤ N) (hr : exp (N^200) ≤ R) (hA : 0 < A) (ha : A ≤ N)
    (hd : (d:ℝ) ≤ N) (l : Fin (2*d) → Fin 2) {x : Config 2 (2*d)}
    (hx : Test N t j x η) (hη : cutoff R ≤ η) (hb : |b| ≤ N^16)
    {z : ℂ} (hz : ‖z‖ < 4) :
    ‖slideChart P hx.axis l x b η z‖ ≤ exp (1000*N^17) := by
  have hp := hA.trans_le ha
  have hγ : 0 < gamma N := by unfold gamma; positivity
  have hb' : |b| ≤ 4*N^16 := by linarith only [hb,abs_nonneg b]
  have h₁ := (Seam.coordinate_range hn hr hη hx.unit).2 (b * Complex.I)
    (by simpa only [Complex.mul_I_im,Complex.ofReal_re] using hb')
  have hsep := separated_of_gap hx.gap hx.regular hγ.le
  have htime := mul_pos hγ hx.pos
  have h₂ := (P t j hx.axis).sample_norm hν hA h₁ l (sliding t j x z) (axisOrder t x)
    (fun i m him => by
      have hu := time_apart hsep him
      have h₃ := slide_gap (u := x (axisOrder t x m) - x (axisOrder t x i))
        hx.axis (P t j hx.axis).second.symm hz (htime.le.trans hu) hu b
      rw [← Seam.moved_sub] at h₃
      exact h₃)
  rw [Complex.mul_I_im, Complex.ofReal_re] at h₂
  have hnm : (((2*d:ℕ)):ℝ) ≤ 2*N := by push_cast; linarith only [hd]
  have hw : 0 ≤ weight d η := pow_nonneg hx.pos.le _
  rw [slideChart, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw]
  refine (mul_le_mul_of_nonneg_left h₂ hw).trans ?_
  rw [show weight d η = η^(16*(2*d)) by rw [weight, show 32*d=16*(2*d) by omega]]
  exact leg_disk hn hA ha hx.pos hx.unit hb' hnm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Angular
end
