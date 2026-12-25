module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Join
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Source.Mean

/-! Polynomials in all colours at given squared radii. For every colour plane they are
combinations of products of planar polynomials and transverse monomials. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle

open MeasureTheory
open scoped NNReal ComplexConjugate
open LayerBridge.Capacity (exchange)
open QuantumFieldTheory.SpinField.Critical.Charge (coord Transverse Residual spinProj)
open Duration.Cut Graph.Bridge
open Product (rotateAll mean_rotateAll)
open Graph.Source (average average_re coord_flip)
open MvPolynomial (X C pderiv)

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b : Fin N} {u v : E → I} {J : E → ℝ}
  {q : I → ℝ}

/-- Polynomials in the coordinates of all spins. -/
abbrev Field (I : Type) (N : ℕ+) := MvPolynomial (I × Fin N) ℂ

/-- The coordinates at the squared radii `q`. -/
def spot (q : I → ℝ) (σ : I → Spin N) (p : I × Fin N) : ℂ := ((√(q p.1) * (σ p.1).val p.2 : ℝ) : ℂ)

/-- The mean of a polynomial at the squared radii `q`. -/
def mom (u v : E → I) (J : E → ℝ) (F : Field I N) (q : I → ℝ) : ℂ :=
  average u v (dim u v J q) fun σ => MvPolynomial.eval (spot q σ) F

/-- Planar polynomials as polynomials of the coordinates of the plane. -/
def embed (I : Type) (a b : Fin N) : Duration.Cut.Poly I →+* Field I N :=
  MvPolynomial.eval₂Hom (C.comp (algebraMap ℝ≥0 ℂ))
    (Sum.elim (fun x => X (x, a) + C Complex.I * X (x, b)) fun x => X (x, a) - C Complex.I * X (x, b))

/-- A monomial of the transverse coordinates. -/
def cross (a b : Fin N) (m : I × Residual a b → ℕ) : Field I N := ∏ p, X (p.1, p.2.val) ^ m p

/-- The same monomial as a reading. -/
def crossing (a b : Fin N) (m : I × Residual a b → ℕ) (τ : I → Transverse a b) : ℝ :=
  ∏ p, τ p.1 p.2 ^ m p

theorem continuous_crossing (m : I × Residual a b → ℕ) : Continuous (crossing a b m) :=
  continuous_finsetProd _ fun p _ =>
    ((EuclideanSpace.proj p.2).continuous.comp (continuous_apply p.1)).pow _

omit [Fintype I] in
theorem eval_embed (σ : I → Spin N) (f : Duration.Cut.Poly I) :
    MvPolynomial.eval (spot q σ) (embed I a b f) = planar (plane a b q σ) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [embed, planar]
  | add f h hf hh => simp only [map_add, hf, hh]
  | mul_X f x hf =>
    rw [map_mul, map_mul, map_mul, hf]
    refine congrArg _ ?_
    rcases x with x | x
    · simp [embed, planar, plane, spot, coord]
      ring
    · simp [embed, planar, plane, spot, coord]
      ring

theorem eval_cross (σ : I → Spin N) (m : I × Residual a b → ℕ) :
    MvPolynomial.eval (spot q σ) (cross a b m) = (crossing a b m (across a b q σ) : ℂ) := by
  simp only [cross, crossing, map_prod, map_pow, MvPolynomial.eval_X, Complex.ofReal_prod,
    Complex.ofReal_pow]
  rfl

theorem spinProj_flip (a b : Fin N) (s : Spin N) :
    spinProj a b (rotateSpin (Graph.Source.flip b) s) = spinProj a b s := by
  refine Subtype.ext ?_
  ext k
  change (Graph.Source.flip b s.val) k.val = s.val k.val
  rw [Graph.Source.flip, LinearIsometryEquiv.piLpCongrRight_apply]
  simp [k.property.2]

omit [Fintype I] in
theorem planar_conj (w : I → ℂ) (f : Duration.Cut.Poly I) :
    planar (fun x => conj (w x)) f = conj (planar w f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    simp only [planar, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
    exact (Complex.conj_ofReal _).symm
  | add f h hf hh => simp only [map_add, hf, hh]
  | mul_X f x hf =>
    rw [map_mul, map_mul, map_mul, hf]
    rcases x with x | x <;> simp [planar]

/-- The mean of a product of a planar polynomial and a transverse monomial. -/
theorem mom_product (h : a ≠ b) (f : Duration.Cut.Poly I) (m : I × Residual a b → ℕ) (q : I → ℝ) :
    mom u v J (embed I a b f * cross a b m) q =
      (level u v J a b (crossing a b m) f q : ℂ) := by
  have he : mom u v J (embed I a b f * cross a b m) q = average u v (dim u v J q) fun σ =>
      planar (plane a b q σ) f * (crossing a b m (across a b q σ) : ℂ) := by
    simp only [mom, map_mul, eval_embed, eval_cross]
  have hs : Continuous fun σ : I → Spin N => (q, σ) := by fun_prop
  have hc : Continuous fun σ : I → Spin N =>
      planar (plane a b q σ) f * (crossing a b m (across a b q σ) : ℂ) :=
    ((continuous_plane a b f).comp hs).mul (Complex.continuous_ofReal.comp
      ((continuous_crossing m).comp ((continuous_across a b).comp hs)))
  have hf (σ : I → Spin N) : planar (plane a b q (rotateAll (Graph.Source.flip b) σ)) f *
      (crossing a b m (across a b q (rotateAll (Graph.Source.flip b) σ)) : ℂ) =
      conj (planar (plane a b q σ) f * (crossing a b m (across a b q σ) : ℂ)) := by
    have h1 : plane a b q (rotateAll (Graph.Source.flip b) σ) = fun x => conj (plane a b q σ x) := by
      funext x
      simp only [plane, rotateAll, coord_flip h, map_mul, Complex.conj_ofReal]
    have h2 : across a b q (rotateAll (Graph.Source.flip b) σ) = across a b q σ := by
      funext x
      simp only [across, rotateAll, spinProj_flip]
    rw [h1, h2, map_mul, Complex.conj_ofReal, planar_conj]
  rw [he]
  apply Complex.ext
  · rw [average_re hc, Complex.ofReal_re, level]
    simp only [Complex.re_mul_ofReal]
  · have h1 := average_re (u := u) (v := v) (J := dim u v J q) (F := fun σ => -Complex.I *
      (planar (plane a b q σ) f * (crossing a b m (across a b q σ) : ℂ))) (continuous_const.mul hc)
    have h2 : Continuous fun σ : I → Spin N => (-Complex.I *
        (planar (plane a b q σ) f * (crossing a b m (across a b q σ) : ℂ))).re :=
      Complex.continuous_re.comp (continuous_const.mul hc)
    have h3 := mean_rotateAll (u := u) (v := v) (J := dim u v J q) (Graph.Source.flip b) h2
    simp only [hf] at h3
    have h4 (z : ℂ) : (-Complex.I * conj z).re = -(-Complex.I * z).re := by simp
    simp only [h4, LayerBridge.Capacity.mean_neg] at h3
    rw [Graph.Source.average_const_mul] at h1
    have h5 (z : ℂ) : (-Complex.I * z).re = z.im := by simp
    rw [h5] at h1
    rw [h1, Complex.ofReal_im]
    linarith only [h3]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle
end
