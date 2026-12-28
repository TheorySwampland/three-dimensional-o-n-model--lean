module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Repeat.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Permute

/-! # Exchange of the two stress integrations -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Repeat

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open WardFlux.Single (Killing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ → ℕ}
    {ι : Type} {Y : ι → PointSource n} {H : PointSource.Collection ι}
    {τ : Fin 3 × Fin 3 → ι} {m : ℕ} {l : Fin m → ι} {y : Config 2 m}
    {V W : Point 2 → Point 2} {f g k : Point 2 → ℝ} {x u : Point 2}

/-- The first two insertions are exchanged at the same time as their labels. -/
theorem swap_cons {α : Type} (a b : α) (l : Fin m → α) :
    Fin.cons a (Fin.cons b l) ∘ Equiv.swap 0 1 = Fin.cons b (Fin.cons a l) :=
  Matrix.cons_cons_comp_swap_zero_one a b l

theorem swap (hj : PointSource.Joint ν Y H) (hn : Tendsto n atTop atTop)
    (a b : ι) (l : Fin m → ι) (hi : Function.Injective (Fin.cons x (Fin.cons u y))) :
    H (m+2) (Fin.cons a (Fin.cons b l)) (Fin.cons x (Fin.cons u y)) =
      H (m+2) (Fin.cons b (Fin.cons a l)) (Fin.cons u (Fin.cons x y)) := by
  have h := hj.permute hn (Fin.cons a (Fin.cons b l)) hi (Equiv.swap 0 1)
  rw [swap_cons,swap_cons] at h
  exact h.symm

private theorem reorder (F : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    (∑ a, ∑ b, ∑ i, ∑ j, F a b i j) = ∑ i, ∑ j, ∑ a, ∑ b, F a b i j := by
  have h : (∑ p : Fin 3 × Fin 3, ∑ q : Fin 3 × Fin 3, F p.1 p.2 q.1 q.2) =
      ∑ q : Fin 3 × Fin 3, ∑ p : Fin 3 × Fin 3, F p.1 p.2 q.1 q.2 := Finset.sum_comm
  simpa only [Fintype.sum_prod_type] using h

theorem pair_swap (hj : PointSource.Joint ν Y H) (hn : Tendsto n atTop atTop)
    (hy : Function.Injective y) (h₁ : Flat y f) (h₂ : Flat y g) (h : Apart f g) :
    pair H τ l y V f W g x u = pair H τ l y W g V f u x := by
  by_cases hx : x ∈ tsupport (fderiv ℝ f)
  · by_cases hu : u ∈ tsupport (fderiv ℝ g)
    · have hi := h.separated hy h₁ h₂ hx hu
      simp only [pair,T,Finset.mul_sum]
      rw [reorder]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [swap hj hn (τ (i,j)) (τ (a,b)) l hi,mul_left_comm]
    rw [right_zero hu,left_zero hu]
  rw [left_zero hx,right_zero hx]

/-- Insert the charge of the second velocity inside the first integration. -/
def line (H : PointSource.Collection ι) (τ : Fin 3 × Fin 3 → ι)
    (l : Fin m → ι) (y : Config 2 m) (V : Point 2 → Point 2) (f : Point 2 → ℝ)
    (W : Point 2 → Point 2) (g : Point 2 → ℝ) (x : Point 2) : ℝ :=
  ∑ a, ∑ b, weight V f x a b / 2 *
    charge H τ (Fin.cons (τ (a,b)) l) (Fin.cons x y) W g

theorem integrate (hj : PointSource.Joint ν Y H) (hy : Function.Injective y)
    (h₁ : Flat y f) (hW : ContDiff ℝ ∞ W) (hg : ContDiff ℝ ∞ g)
    (hd : HasCompactSupport g) (h₂ : Flat y g) (h : Apart f g) (x : Point 2) :
    (∫ u, pair H τ l y V f W g x u) = line H τ l y V f W g x := by
  by_cases hx : x ∈ tsupport (fderiv ℝ f)
  · have hi (a b : Fin 3) := (integrable (τ := τ) (l := Fin.cons (τ (a,b)) l)
      hj (prepend hy h₁ hx) hW hg hd (h.flat h₂ hx)).const_mul (weight V f x a b / 2)
    unfold pair line charge
    rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun b _ => hi a b)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ (fun b _ => hi a b)]
    exact Finset.sum_congr rfl fun b _ => integral_const_mul _ _
  simp [pair,line,vanishes V hx]

theorem line_integrable (hj : PointSource.Joint ν Y H) (hy : Function.Injective y)
    (hV : ContDiff ℝ ∞ V) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (h₁ : Flat y f)
    (hW : ContDiff ℝ ∞ W) (hg : ContDiff ℝ ∞ g) (hd : HasCompactSupport g) (h₂ : Flat y g)
    (h : Apart f g) : Integrable (line H τ l y V f W g) := by
  have hp := (pair_integrable (τ := τ) (l := l) hj hy hV hf hc h₁ hW hg hd h₂ h).integral_prod_left
  simpa only [Function.uncurry,integrate hj hy h₁ hW hg hd h₂ h] using hp

theorem exchange (hj : PointSource.Joint ν Y H) (hn : Tendsto n atTop atTop)
    (l : Fin m → ι) (hy : Function.Injective y)
    (hV : ContDiff ℝ ∞ V) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (h₁ : Flat y f)
    (hW : ContDiff ℝ ∞ W) (hg : ContDiff ℝ ∞ g) (hd : HasCompactSupport g) (h₂ : Flat y g)
    (h : Apart f g) (h' : Apart g f) :
    (∫ x, line H τ l y V f W g x) = ∫ u, line H τ l y W g V f u := by
  have hp := integral_integral_swap
    (pair_integrable (τ := τ) (l := l) hj hy hV hf hc h₁ hW hg hd h₂ h)
  simp_rw [integrate hj hy h₁ hW hg hd h₂ h] at hp
  rw [hp]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  rw [← integrate hj hy h₂ hV hf hc h₁ h']
  exact integral_congr_ae (ae_of_all _ fun _ => pair_swap hj hn hy h₁ h₂ h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Repeat
end
