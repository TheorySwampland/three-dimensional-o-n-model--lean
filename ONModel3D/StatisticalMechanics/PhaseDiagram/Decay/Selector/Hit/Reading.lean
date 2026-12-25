module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit.PlaneTransfer
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Charge
import Mathlib.Tactic

/-! Complex predictions of a root spin and its double label. Their defining
pairings hold against every continuous complex function of the observed spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit

open Filter Function MeasureTheory Set
open Far.Domination (link lookOn continuous_lookOn tendsto_mean tendsto_reading)
open scoped Topology BoundedContinuousFunction

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {B : Finset Site} {y : Site}
  {M : SpinConfiguration N → Fin N → ℝ} {G : SpinConfiguration N → Fin N → Fin N → ℝ}
  {δ c : ℝ} {i j : Fin N}

open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open Far (square square_nonneg)
open scoped ComplexConjugate

variable {X Y : SpinConfiguration N → ℂ} {a b : ℝ}

theorem compact_integrable {f : SpinConfiguration N → ℝ} (hf : Continuous f) :
    Integrable f ν.toMeasure := hf.integrable_of_hasCompactSupport (.of_compactSpace _)

def pairing (ν : ProbabilityMeasure (SpinConfiguration N)) (X Y : SpinConfiguration N → ℂ) : ℝ :=
  ∫ σ, (X σ * conj (Y σ)).re ∂ν.toMeasure

theorem pairing_comm (ν : ProbabilityMeasure (SpinConfiguration N)) (X Y : SpinConfiguration N → ℂ) :
    pairing ν X Y = pairing ν Y X := by
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem pairing_self (ν : ProbabilityMeasure (SpinConfiguration N)) (X : SpinConfiguration N → ℂ) :
    pairing ν X X = square ν X := by
  simp only [pairing, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, square]

theorem pairing_div (ν : ProbabilityMeasure (SpinConfiguration N)) (X Y : SpinConfiguration N → ℂ)
    (a : ℝ) : pairing ν (fun σ => X σ / a) Y = pairing ν X Y / a := by
  simp only [pairing, div_mul_eq_mul_div, Complex.div_ofReal_re, integral_div]

theorem pairing_components (ν : ProbabilityMeasure (SpinConfiguration N)) (hX : Continuous X)
    (hY : Continuous Y) : pairing ν X Y =
      (∫ σ, (Y σ).re * (X σ).re ∂ν.toMeasure) + ∫ σ, (Y σ).im * (X σ).im ∂ν.toMeasure := by
  rw [← integral_add (f := fun σ => (Y σ).re * (X σ).re) (g := fun σ => (Y σ).im * (X σ).im)
    (compact_integrable ((Complex.continuous_re.comp hY).mul
    (Complex.continuous_re.comp hX))) (compact_integrable ((Complex.continuous_im.comp hY).mul
      (Complex.continuous_im.comp hX)))]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Continuous complex prediction in the sense of the real scalar product. -/
structure Reads (ν : ProbabilityMeasure (SpinConfiguration N)) (B : Finset Site)
    (F X : SpinConfiguration N → ℂ) : Prop where
  continuous : Continuous X
  depends : DependsOn X (B : Set Site)
  eq : ∀ Y : SpinConfiguration N → ℂ, Continuous Y → DependsOn Y (B : Set Site) →
    pairing ν X Y = pairing ν F Y

theorem Reads.self {F : SpinConfiguration N → ℂ} (h : Reads ν B F X) :
    pairing ν F X = square ν X :=
  (h.eq X h.continuous h.depends).symm.trans (pairing_self _ _)

theorem Reads.div {F : SpinConfiguration N → ℂ} (h : Reads ν B F X) (a : ℝ) :
    Reads ν B (fun σ => F σ / a) (fun σ => X σ / a) := by
  refine ⟨h.continuous.div_const _, fun _ _ he => congrArg (· / (a : ℂ)) (h.depends he),
    fun Y hY hB => ?_⟩
  rw [pairing_div, pairing_div, h.eq Y hY hB]

theorem reads_of_parts {F : SpinConfiguration N → ℂ} (hF : Continuous F) (hX : Continuous X)
    (hr : Projects ν B (fun σ => (F σ).re) (fun σ => (X σ).re))
    (hi : Projects ν B (fun σ => (F σ).im) (fun σ => (X σ).im)) : Reads ν B F X := by
  refine ⟨hX, fun σ τ he => Complex.ext (hr.depends he) (hi.depends he), fun Y hY hB => ?_⟩
  rw [pairing_components ν hX hY, pairing_components ν hF hY]
  exact congrArg₂ (· + ·) (hr.pairing _ (Complex.continuous_re.comp hY)
    fun _ _ he => congrArg Complex.re (hB he)) (hi.pairing _ (Complex.continuous_im.comp hY)
      fun _ _ he => congrArg Complex.im (hB he))

theorem Projects.sub {F F' X X' : SpinConfiguration N → ℝ} (h : Projects ν B F X)
    (h' : Projects ν B F' X') (hF : Continuous F) (hF' : Continuous F') :
    Projects ν B (fun σ => F σ - F' σ) (fun σ => X σ - X' σ) := by
  refine ⟨h.continuous.sub h'.continuous, fun _ _ he => congrArg₂ (· - ·) (h.depends he)
    (h'.depends he), fun ψ hψ hs => ?_⟩
  simp only [mul_sub]
  rw [integral_sub (compact_integrable (hψ.fun_mul h.continuous))
      (compact_integrable (hψ.fun_mul h'.continuous)), integral_sub (compact_integrable (hψ.fun_mul hF))
        (compact_integrable (hψ.fun_mul hF')), h.pairing _ hψ hs, h'.pairing _ hψ hs]

theorem Projects.mul {F X : SpinConfiguration N → ℝ} (h : Projects ν B F X) (a : ℝ) :
    Projects ν B (fun σ => a * F σ) (fun σ => a * X σ) := by
  refine ⟨continuous_const.mul h.continuous, fun _ _ he => congrArg (a * ·) (h.depends he),
    fun ψ hψ hs => ?_⟩
  simp only [mul_left_comm _ a, integral_const_mul, h.pairing _ hψ hs]

theorem Response.magnetic (h : Response ν B y M G) (i j : Fin N) :
    Reads ν B (fun σ => coord i j (σ y)) (fun σ => spin i j (M σ)) := by
  have hM : Continuous M := continuous_pi fun a => (h.first a).continuous
  refine reads_of_parts (Growth.continuous_site _ _ _) ((continuous_spin i j).comp hM) ?_ ?_
  · simpa [coord, spin] using h.first i
  · simpa [coord, spin] using h.first j

theorem Response.quadratic (h : Response ν B y M G) (i j : Fin N) :
    Reads ν B (fun σ => coord i j (σ y) ^ 2) (fun σ => tensor i j (G σ)) := by
  have hG : Continuous G := continuous_pi fun a => continuous_pi fun b => (h.second a b).continuous
  have hc (a : Fin N) : Continuous fun σ : SpinConfiguration N => (σ y).val a :=
    ((EuclideanSpace.proj a).continuous.comp continuous_subtypeVal).comp (continuous_apply y)
  refine reads_of_parts ((Growth.continuous_site _ _ _).pow 2) ((continuous_tensor i j).comp hG) ?_ ?_
  · simpa [coord, tensor, sq, Complex.mul_re, Complex.mul_im] using
      (h.second i i).sub (h.second j j) ((hc i).fun_mul (hc i)) ((hc j).fun_mul (hc j))
  · have he (s : Spin N) : (coord i j s ^ 2).im = 2 * (s.val i * s.val j) := by
      simp [coord, sq, Complex.mul_im]
      ring
    simpa [he, tensor, mul_assoc] using (h.second i j).mul 2

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit
end
