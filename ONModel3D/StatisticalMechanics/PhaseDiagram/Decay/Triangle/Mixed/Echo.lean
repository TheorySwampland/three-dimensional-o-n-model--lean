module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Mixed.Window
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Quad
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Shift.Action
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Reflected

/-! The reflected square of a word of two windows for plateau/spread.md, (1): it
decreases with the distance of the plane, and for a mean over translations it is a double
sum of tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle

open MeasureTheory
open Duration (Window window windowed)
open Fourth (reflect)
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection (complex_sq_le complex_nonneg)
open Ratio (echo continuous_window)
open Ratio.Trace (slide window_map)
open scoped ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {U : SpinConfiguration N → ℂ} {S : Finset Site} {n : Normal} {k h : ℤ}

theorem echo_nonneg (hr : IsReflectionPositiveState ν.toMeasure) (hU : Continuous U)
    (hS : DependsOn U (S : Set Site)) (hs : ∀ x ∈ S, n.ht x ≤ k) : 0 ≤ echo ν U n k :=
  complex_nonneg hr n S.finite_toSet (.inl hs) hU fun _ _ h => hS h

/-- A farther plane has a smaller reflected square. -/
theorem echo_antitone (hr : IsReflectionPositiveState ν.toMeasure) (hU : Continuous U)
    (hS : DependsOn U (S : Set Site)) (hs : ∀ x ∈ S, n.ht x ≤ k) (hk : k ≤ h) :
    echo ν U n h ≤ echo ν U n k := by
  classical
  have hm (m : ℤ) : Continuous fun σ : SpinConfiguration N => σ ∘ n.mirror m :=
    continuous_pi fun x => continuous_apply (n.mirror m x)
  have h1 := complex_sq_le hr n (k := k) (j := 2 * h - k) (by omega) S.finite_toSet hs
    (S.image (n.mirror h)).finite_toSet (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      have := hs x hx
      rw [Set.mem_ofPred_eq, n.ht_mirror]
      omega) hU (fun _ _ h => hS h) (hU.comp (hm h)) fun σ τ hst => hS fun x hx =>
        hst (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
  have h2 : (∫ σ, (U (σ ∘ n.mirror h) * conj (U ((σ ∘ n.mirror (2 * h - k)) ∘ n.mirror h))).re
      ∂ν.toMeasure) = echo ν U n k := by
    have hc : Continuous fun σ : SpinConfiguration N => (U σ * conj (U (σ ∘ n.mirror k))).re :=
      Complex.continuous_re.comp (hU.mul (Complex.continuous_conj.comp (hU.comp (hm k))))
    rw [echo, ← Ratio.Trace.Shift.integral_preserving (n.mirror_preserving hr h) hc]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    have he : (σ ∘ n.mirror (2 * h - k)) ∘ n.mirror h = (σ ∘ n.mirror h) ∘ n.mirror k := by
      funext x
      simp only [Function.comp_apply, n.mirror_comp]
      congr 3
      omega
    simp only [he]
  have h3 := echo_nonneg hr hU hS hs
  rw [Function.comp_def, h2] at h1
  change echo ν U n h ^ 2 ≤ echo ν U n k * echo ν U n k at h1
  rw [← sq] at h1
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq h1 h3)

/-- The observable of two positive windows. -/
def word (i j : Fin N) (P q : Window) (σ : SpinConfiguration N) : ℂ :=
  window i j P σ * window i j q σ

theorem continuous_word (P q : Window) : Continuous (word (N := N) i j P q) :=
  (continuous_window i j P).mul (continuous_window i j q)

theorem depends_word (P q : Window) :
    DependsOn (word (N := N) i j P q) ((P.support ∪ q.support : Finset Site) : Set Site) := by
  intro σ τ hst
  have hw {f : Window} (hf : f.support ⊆ P.support ∪ q.support) :
      window i j f σ = window i j f τ :=
    Finset.sum_congr rfl fun x hx => by simp only [hst x (Finset.mem_coe.mpr (hf hx))]
  rw [word, word, hw Finset.subset_union_left, hw Finset.subset_union_right]

theorem spread_word (w P q : Window) (σ : SpinConfiguration N) :
    Ratio.Trace.spread w (word i j P q) σ =
      ∑ a ∈ w.support, (w a : ℂ) * word i j (slide a P) (slide a q) σ := by
  refine Finset.sum_congr rfl fun a _ => ?_
  have h (f : Window) : window i j (slide a f) σ = window i j f fun x => σ (x + a) :=
    (window_map f (· + a) σ).symm
  simp only [word, h]

theorem echo_spread_word (w P q : Window) (n : Normal) (m : ℤ) :
    echo ν (Ratio.Trace.spread w (word i j P q)) n m =
      ∑ a ∈ w.support, w a * ∑ b ∈ w.support, w b * windowed i j ν {slide a P, slide a q}
        {reflect n m (slide b P), reflect n m (slide b q)} := by
  have hc (a b : Site) := Ratio.integrable (ν := ν) (continuous_four (i := i) (j := j)
    (slide a P) (slide a q) (reflect n m (slide b P)) (reflect n m (slide b q)))
  have he (a b : Site) : w a * (w b * windowed i j ν {slide a P, slide a q}
      {reflect n m (slide b P), reflect n m (slide b q)}) =
      ∫ σ, w a * (w b * (Duration.spread i j {slide a P, slide a q}
        {reflect n m (slide b P), reflect n m (slide b q)} σ).re) ∂ν.toMeasure := by
    rw [integral_const_mul, integral_const_mul, windowed,
      Ratio.re_integral (continuous_four _ _ _ _)]
  simp only [Finset.mul_sum, he]
  have hi (a b : Site) := ((hc a b).re.const_mul (w b)).const_mul (w a)
  have h1 (a : Site) := integral_finsetSum w.support fun b (_ : b ∈ w.support) => hi a b
  have h2 := integral_finsetSum w.support fun a (_ : a ∈ w.support) =>
    integrable_finsetSum w.support fun b (_ : b ∈ w.support) => hi a b
  simp only [h1] at h2
  refine Eq.trans ?_ h2
  rw [echo]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  beta_reduce
  rw [spread_word, spread_word, map_sum, Finset.sum_mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h3 (f : Window) : window i j f (σ ∘ n.mirror m) = window i j (reflect n m f) σ :=
    window_map f _ σ
  rw [word, word, h3, h3, map_mul, Complex.conj_ofReal, map_mul]
  have h4 : Duration.spread i j {slide a P, slide a q}
      {reflect n m (slide b P), reflect n m (slide b q)} σ =
      window i j (slide a P) σ * window i j (slide a q) σ *
        (conj (window i j (reflect n m (slide b P)) σ) *
          conj (window i j (reflect n m (slide b q)) σ)) := by
    simp [Duration.spread]
  change _ = w a * (w b * (Duration.spread i j {slide a P, slide a q}
    {reflect n m (slide b P), reflect n m (slide b q)} σ).re)
  rw [h4, ← Complex.re_ofReal_mul, ← Complex.re_ofReal_mul]
  congr 1
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle
end
