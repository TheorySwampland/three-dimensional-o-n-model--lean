module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Even.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Even.Difference

/-! Write real mixed moments as finite averages of charged words on the same field law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even

open Critical Collision MeasureTheory
open Stress.Fixed.Construction

variable {Q : FieldLaw 2} (hr : FirstZero.RegularLaw Q) (f g : RealTest)

def component (f : RealTest) (w : Field 2) := w (componentTest 0 f)

private theorem component_eq (w : Field 2) :
    component f w = (magnetic w f).re := by simp [component,magnetic]

include hr

private theorem leg_integral (n m i j : ℕ) :
    Integrable (fun w => (leg (magnetic w f) n i * leg (magnetic w g) m j).re) Q.toMeasure ∧
    (∫ w, (leg (magnetic w f) n i * leg (magnetic w g) m j).re ∂Q.toMeasure) =
      word (data Q (tests f g)) true false i (n-i) j (m-j) := by
  let p := (List.replicate i true ++ List.replicate j false).map (tests f g)
  let q := (List.replicate (n-i) true ++ List.replicate (m-j) false).map (tests f g)
  have he (w : Field 2) :
      (p.map (magnetic w)).prod * starRingEnd ℂ (q.map (magnetic w)).prod =
        leg (magnetic w f) n i * leg (magnetic w g) m j := by
    simp only [p,q,List.map_append,List.map_replicate,tests,List.prod_append,
      List.prod_replicate,map_mul,map_pow,leg]
    exact mul_mul_mul_comm _ _ _ _
  have hi := integrable_word hr.products p q
  simp only [he] at hi
  refine ⟨hi.re,?_⟩
  change _ = (moment Q p q).re
  rw [moment]
  simp only [he]
  exact integral_re hi

theorem mixed (n m : ℕ) :
    Integrable (fun w => component f w^n * component g w^m) Q.toMeasure ∧
    (∫ w, component f w^n * component g w^m ∂Q.toMeasure) =
      average n fun i => average m fun j =>
        word (data Q (tests f g)) true false i (n-i) j (m-j) := by
  let L (i j : ℕ) (w : Field 2) := (leg (magnetic w f) n i * leg (magnetic w g) m j).re
  have hi (i j : ℕ) : Integrable (L i j) Q.toMeasure ∧ (∫ w, L i j w ∂Q.toMeasure) =
      word (data Q (tests f g)) true false i (n-i) j (m-j) :=
    leg_integral hr f g n m i j
  have h₁ (i : ℕ) := integral_average m (L i) (fun j => (hi i j).1)
  have h₂ := integral_average n (fun i w => average m fun j => L i j w)
    (fun i => (h₁ i).1)
  have he : (fun w => component f w^n * component g w^m) =
      fun w => average n fun i => average m fun j => L i j w := by
    funext w
    rw [component_eq,component_eq]
    exact expand_mul _ _ n m
  rw [he]
  refine ⟨h₂.1,h₂.2.trans ?_⟩
  simp_rw [fun i => (h₁ i).2,fun i j => (hi i j).2]

theorem mixed_left (u : RealTest) (n : ℕ) :
    (∫ w, component f w^n ∂Q.toMeasure) =
      average n fun i => single (data Q (tests f u)) true i (n-i) := by
  simpa only [pow_zero,mul_one,average_zero,word,single,tsub_zero,List.replicate_zero,
    List.append_nil] using (mixed hr f u n 0).2

theorem mixed_right (u : RealTest) (m : ℕ) :
    (∫ w, component g w^m ∂Q.toMeasure) =
      average m fun j => single (data Q (tests u g)) false j (m-j) := by
  simpa only [pow_zero,one_mul,average_zero,word,single,tsub_zero,List.replicate_zero,
    List.nil_append] using (mixed hr u g 0 m).2

theorem moment_bound {A D : ℝ} (h : Bounds (data Q (tests f g)) A D) (n m : ℕ) :
    (∫ w, component f w^(2*n) * component g w^(2*m) ∂Q.toMeasure) ≤
      (∫ w, component f w^(2*n) ∂Q.toMeasure) *
      (∫ w, component g w^(2*m) ∂Q.toMeasure) + cost A n m * D^2 := by
  let F := data Q (tests f g)
  rw [(mixed hr f g _ _).2,mixed_left hr f g,mixed_right hr g f]
  calc
    _ ≤ average (2*n) (fun i => average (2*m) (fun j =>
          single F true i (2*n-i) * single F false j (2*m-j) + cost A n m * D^2)) := by
      refine average_mono fun i hi => average_mono fun j hj => ?_
      exact h.difference (by decide) (by omega) (by omega)
    _ = _ := by
      simp only [average_add,average_const,mul_average (2*m),average_mul (2*n),F]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even
end
