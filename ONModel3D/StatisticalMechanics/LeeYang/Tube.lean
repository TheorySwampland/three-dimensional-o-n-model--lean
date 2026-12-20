module

public import ONModel3D.StatisticalMechanics.LeeYang.Line
public import ONModel3D.StatisticalMechanics.LeeYang.Rayleigh
import ONModel3D.StatisticalMechanics.LeeYang.Multiplicity

/-! Nonvanishing on the tube of hyperbolic directions and the two-variable
upper half-plane restriction, continuity/cone-heat.md, lines 7–11, and
continuity/last-axis.md, lines 22–34. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open MvPolynomial

variable {ι : Type*} {P : MvPolynomial ι ℝ} {d : ℕ} {e a b : ι → ℝ}

theorem complex_line_eval (P : MvPolynomial ι ℝ) (x e : ι → ℝ) (u : ℂ) :
    ((affineLineRestriction x e P).map Complex.ofRealHom).eval u =
      eval₂ Complex.ofRealHom (fun i => (x i : ℂ) + (e i : ℂ) * u) P := by
  rw [Polynomial.eval_map, ← Polynomial.coe_eval₂RingHom, affineLineRestriction,
    map_eval₂Hom, Polynomial.eval₂RingHom_comp_C]
  simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add, Polynomial.eval₂_C,
    Polynomial.eval₂_mul, Polynomial.eval₂_X, Complex.ofRealHom_eq_coe]
  rfl

theorem nonzero_tube_of_line (hp : P.HyperbolicAt e) (z : ι → ℂ)
    (hz : ∀ i, (z i).im = e i)
    (hn : affineLineRestriction (fun i => (z i).re) e P ≠ 0) :
    eval₂ Complex.ofRealHom z P ≠ 0 := by
  intro h
  have hr : ((affineLineRestriction (fun i => (z i).re) e P).map Complex.ofRealHom).IsRoot
      Complex.I := by
    rw [Polynomial.IsRoot, complex_line_eval]
    simpa only [← hz, Complex.re_add_im] using h
  obtain ⟨r, he⟩ := (hp.2 _).mem_range_of_isRoot hn hr
  exact zero_ne_one ((Complex.ofReal_im r).symm.trans ((congrArg Complex.im he).trans Complex.I_im))

theorem nonzero_tube (hP : P.IsHomogeneous d) (hp : P.HyperbolicAt e)
    (z : ι → ℂ) (hz : ∀ i, (z i).im = e i) :
    eval₂ Complex.ofRealHom z P ≠ 0 :=
  nonzero_tube_of_line hp z hz (line_ne_zero hP hp _)

theorem nonzero_pair (hP : P.IsHomogeneous d)
    (hp : ∀ r t : ℝ, 0 < r → 0 < t → P.HyperbolicAt (r • a + t • b))
    (x : ι → ℝ) (s t : ℂ) (hs : 0 < s.im) (ht : 0 < t.im) :
    eval₂ Complex.ofRealHom (fun i => (x i : ℂ) + t * (b i : ℂ) + s * (a i : ℂ)) P ≠ 0 := by
  refine nonzero_tube hP (hp s.im t.im hs ht) _ fun i => ?_
  simp [Complex.mul_im, add_comm]

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
