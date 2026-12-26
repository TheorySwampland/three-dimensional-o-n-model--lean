module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil.Response

/-! On a fixed real ray the marked coordinates give the radial
series of the perturbed source. Its derivatives are taken after this
substitution. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil

open Critical Collision Branch Filter
open scoped Topology

variable {μ : FieldLaw 2} {A : Source} {f : RealTest} {t : ℝ}

theorem value_at_position (hm : RegularLaw μ) (ha : Valid A) (hf : Window f)
    (ht : 0 ≤ t) (hp : 0 < first μ (vary A f t)) :
    value (coeff μ A f) (position μ (vary A f t), (t : ℂ) * position μ (vary A f t)) = 0 :=
  (ray_eq hm ha hf ht _).trans (at_position hm (valid_vary ha hf ht) hp)

theorem jet_ray_eq (hm : RegularLaw μ) (ha : Valid A) (hf : Window f)
    (ht : 0 ≤ t) (j : ℕ) (w : ℂ) :
    jet j (ray (value (coeff μ A f))) (w, (t : ℂ)) =
      iteratedDeriv j (series μ (vary A f t)) w := by
  have he : (fun x => ray (value (coeff μ A f)) (x, (t : ℂ))) = series μ (vary A f t) :=
    funext (ray_eq hm ha hf ht)
  exact congrArg (fun F : ℂ → ℂ => iteratedDeriv j F w) he

theorem jet_ray_zero (hm : RegularLaw μ) (ha : Valid A) (hf : Window f)
    (ht : 0 ≤ t) (hp : 0 < first μ (vary A f t)) {j : ℕ}
    (hj : j < multiplicity μ (vary A f t)) :
    jet j (ray (value (coeff μ A f))) (position μ (vary A f t), (t : ℂ)) = 0 := by
  have hv := valid_vary ha hf ht
  have h0 : series μ (vary A f t) 0 ≠ 0 := (series_zero hm hv).trans_ne one_ne_zero
  rw [jet_ray_eq hm ha hf ht]
  exact (order_spec (series_entire hm hv) h0 (at_position hm hv hp)).2.1 j hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil
