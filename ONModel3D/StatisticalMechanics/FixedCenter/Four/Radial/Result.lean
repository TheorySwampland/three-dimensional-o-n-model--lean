module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Radial.Physical
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Window.Result

/-! Domination of every nonnegative single-edge radial test by a weighted independent Gaussian law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Radial

open Finset MeasureTheory PhaseDiagram Moderate LeeYang
open Four.Stream
open Large.Plane (localRatio)
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {s Δ B : ℝ}

variable [Fintype V] [Fintype E] {G : Graph N V E} {t : E → ℝ}

variable {e : E}

omit [Fintype V] [Fintype E] in
theorem Test.read {f : Window.Sample m → ℝ} (h : Test f) (G : Graph N V E) (e : E)
    (r : History N V E m) (hr : Supported r) (θ : Frame V E m → Circle) :
    f (Window.read e (G.film r θ)) = f (Window.read e (G.film r 1)) := by
  refine h _ _ ⟨fun p => ?_,fun i j => ?_⟩
  · simp only [Window.read,Film.norm_center_film]
  · exact congrFun ((Film.norm_path_film G hr θ ((e,i.1),i.2)).trans
      (Film.norm_path_film G hr 1 ((e,i.1),i.2)).symm) j

theorem Control.reduce (h : Control G t m Δ e)
    {f : Window.Sample m → ℝ} (hf : Measurable f) (hp : ∀ x, 0 ≤ f x) (ht : Test f)
    (hi : Integrable (fun x => Window.bound G.β x * f x) (Window.law G.β m Δ)) :
    Integrable (fun ω => Tilted.weight G t Δ ω * f (Window.read e (G.path Δ ω))) (G.law m Δ) ∧
    (∫ ω, Tilted.weight G t Δ ω * f (Window.read e (G.path Δ ω)) ∂G.law m Δ) ≤
      Tilted.mass G t * ∫ x, Window.bound G.β x * f x ∂Window.law G.β m Δ := by
  obtain ⟨ha,hb⟩ := Window.estimate G h.ht e Window.unit_scale h.size h.bound h.inserts hf hp hi
  simp only [Window.weight_one] at ha hb
  let F (z : Stream.Path N V E m) := f (Window.read e z)
  have hm : Measurable F := hf.comp (Window.continuous_read e m).measurable
  have hh := integrable_test G t h.size hm (fun _ => hp _) (ht.read G e) ha

  have hx : Integrable (fun ω => (G.ratio Δ t (G.path Δ ω) : ℂ) * (F (G.path Δ ω) : ℂ))
      (G.law m Δ) := by
    simp only [← Complex.ofReal_mul]
    exact hh.ofReal
  have he := Lifted.path_integrable G t h.size
    (F := fun z => (F z : ℂ)) (Complex.continuous_ofReal.measurable.comp hm)
    (fun r hr θ => congrArg Complex.ofReal (ht.read G e r hr θ)) ha hx
  refine ⟨hh,le_trans ?_ hb⟩
  rw [he]
  simp only [← Complex.ofReal_mul,integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs]
  exact le_abs_self _

theorem Control.estimate (h : Control G t m Δ e)
    {f : Window.Sample m → ℝ} (hf : Measurable f) (hp : ∀ x, 0 ≤ f x) (ht : Test f)
    (hi : Integrable (fun x => Window.bound G.β x * f x) (Window.law G.β m Δ)) :
    Integrable (fun ω => f (Window.read e (G.path Δ ω))) (Tilted.law G t m Δ) ∧
    (∫ ω, f (Window.read e (G.path Δ ω)) ∂Tilted.law G t m Δ) ≤
      ∫ x, Window.bound G.β x * f x ∂Window.law G.β m Δ := by
  obtain ⟨ha,hb⟩ := h.reduce hf hp ht hi
  constructor
  · rw [Tilted.integrable G t h.size]
    simpa only [Tilted.density,div_mul_eq_mul_div] using ha.div_const (Tilted.mass G t)
  · rw [Tilted.integral_div G t h.size,div_le_iff₀ (Tilted.mass_pos G t),mul_comm]
    exact hb

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Radial
end
