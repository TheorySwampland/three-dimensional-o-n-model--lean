module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Trace.Schwarz
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Trace.Weight

/-! At a fixed site the squared norm of the multiplier can be
completed to one. The missing contribution is a nonnegative reflected integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trace

open MeasureTheory PhaseDiagram LeeYang
open Large.Spectrum (Mirror)
open scoped ComplexConjugate

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] {p : Site →+ T}
  (R : Mirror p 0) (β : ℝ) (i j : Fin N) (t : ℝ)
  {x y : T} {f g : Spin N → ℂ}

def read (p : Site →+ T) (x y : T) (f g : Spin N → ℂ) : ℂ :=
  ∫ σ, f (σ x) * conj (g (σ y)) * weight β p i j t σ ∂prior T N

def wrap (x : T) (f : Spin N → ℂ) (σ : T → Spin N) : ℂ :=
  f (σ x) * half R β i j t σ

theorem continuous_wrap (x : T) (hf : Continuous f) : Continuous (wrap R β i j t x f) :=
  (hf.comp (continuous_apply x)).mul (continuous_half R β i j t)

theorem dependsOn_wrap (hx : x ∈ R.half) (f : Spin N → ℂ) :
    DependsOn (wrap R β i j t x f) R.half := by
  intro σ η h
  rw [wrap, wrap, h x hx, dependsOn_half R β i j t h]

theorem read_wrap (hR : NoCross R) (x y : T) (f g : Spin N → ℂ) :
    form R (wrap R β i j t x f) (wrap R β i j t y g) =
      read β i j t p x (R.map y) f g := by
  unfold form read
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [wrap, Function.comp_apply, weight_eq R β i j t hR, map_mul]
  ring

omit [Fintype T] in
theorem mem_of_fixed (hx : R.map x = x) : x ∈ R.half :=
  (R.cover x).elim id (fun h => hx ▸ h)

theorem fixed_le (hR : NoCross R) (hx : R.map x = x) (hf : Continuous f)
    (hF : ∀ s, ‖f s‖ ≤ 1) :
    (form R (wrap R β i j t x f) (wrap R β i j t x f)).re ≤ Z β p i j t := by
  let g (s : Spin N) := (Real.sqrt (1 - ‖f s‖ ^ 2) : ℂ)
  have hg : Continuous g := Complex.continuous_ofReal.comp
    (continuous_const.sub (hf.norm.pow 2)).sqrt
  have h1 := continuous_wrap R β i j t x hf
  have h2 := continuous_wrap R β i j t x hg
  have hn := form_nonneg R h2 (dependsOn_wrap R β i j t (mem_of_fixed R hx) g)
  refine le_trans (le_add_of_nonneg_right hn) (le_of_eq ?_)
  rw [← Complex.add_re, Z, form, form, ← integral_add (integrable_form R h1 h1)
    (integrable_form R h2 h2)]
  congr 1
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have hg' : g (σ x) * conj (g (σ x)) = 1 - (‖f (σ x)‖ : ℂ) ^ 2 := by
    have hn' := sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) (hF (σ x)) (n := 2))
    rw [show g (σ x) = (Real.sqrt (1 - ‖f (σ x)‖ ^ 2) : ℂ) from rfl,
      Complex.conj_ofReal, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt hn']
    push_cast
    rfl
  simp only [wrap, Function.comp_apply, hx, map_mul, weight_eq R β i j t hR]
  rw [mul_mul_mul_comm (f (σ x)), mul_mul_mul_comm (g (σ x)), Complex.mul_conj', hg']
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trace
end
