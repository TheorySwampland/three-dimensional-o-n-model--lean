module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Shift

/-! One layer of corrected overlap and its mean, deficit-mirror.md, L2.3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror

open Finset

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {p : ℤ} {K R w : ℕ} {b : ℝ} {a : ℤ → ℝ} {S : Finset Site} {E : Site → Site → ℝ}

theorem signal_continuous (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (x : Site) : Continuous (signalAt i j ν R x) :=
  (Cumulant.Model.continuous_amp i j x).div_const _

theorem signal_flip (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (p : ℤ) (x : Site) (σ : SpinConfiguration N) :
    signalAt i j ν R x (flip p σ) = signalAt i j ν R (reflect p x) σ := rfl

theorem signal_move (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (u : ℤ) (x : Site) (σ : SpinConfiguration N) :
    signalAt i j ν R x (Cumulant.Model.move (axis u) σ) = signalAt i j ν R (slide u x) σ := by
  rw [slide_eq]
  rfl

/-- The pair with a common shift by `8 w m`. -/
def doublet (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) (p : ℤ)
    (w : ℕ) (x y : Site) (m : ℤ) (σ : SpinConfiguration N) : ℝ :=
  signalAt i j ν R (slide (8*w*m) x) σ * signalAt i j ν R (slide (8*w*m) (reflect p y)) σ

/-- The corrected overlap at one depth. -/
def layer (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R K : ℕ) (p : ℤ)
    (S : Finset Site) (w : ℕ) (E : Site → Site → ℝ) (a : ℤ → ℝ) (σ : SpinConfiguration N) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ S, E x y * ∑ m ∈ Icc (-(K:ℤ)) K, a m * doublet i j ν R p w x y m σ

theorem doublet_continuous (x y : Site) (m : ℤ) : Continuous (doublet i j ν R p w x y m) :=
  (signal_continuous _ _ _ _ _).mul (signal_continuous _ _ _ _ _)

theorem layer_continuous : Continuous (layer i j ν R K p S w E a) :=
  continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
    continuous_const.mul (continuous_finsetSum _ fun m _ =>
      continuous_const.mul (doublet_continuous x y m))

theorem corrected_doublet (x y : Site) (σ : SpinConfiguration N) :
    ∑ m ∈ Icc (-(K:ℤ)) K, a m * doublet i j ν R p w x y m σ =
      Source.moved (8*w*K) (coarseWeight K w a)
        (fun τ => signalAt i j ν R x τ * signalAt i j ν R (reflect p y) τ) σ := by
  rw [moved_coarse]
  simp only [doublet, signal_move]

theorem mean_doublet (hr : IsReflectionPositiveState ν.toMeasure) (x y : Site) (m : ℤ) :
    ∫ σ, doublet i j ν R p w x y m σ ∂ν.toMeasure =
      ∫ σ, signalAt i j ν R x σ * signalAt i j ν R (reflect p y) σ ∂ν.toMeasure := by
  simp only [doublet, ← signal_move]
  exact Ratio.Trace.Shift.integral_preserving (Ratio.Trace.Shift.stationary hr (axis (8*w*m)))
    ((signal_continuous i j ν R x).mul (signal_continuous i j ν R (reflect p y)))

theorem mean_layer (hr : IsReflectionPositiveState ν.toMeasure) (ha : Shift K b a) (hK : 0 < K) :
    ∫ σ, layer i j ν R K p S w E a σ ∂ν.toMeasure = 0 := by
  have h₁ (x y : Site) (m : ℤ) (_ : m ∈ Icc (-(K:ℤ)) K) :=
    ((doublet_continuous (i := i) (j := j) (ν := ν) (R := R) (p := p) (w := w) x y m).integrable_of_hasCompactSupport
      (μ := ν.toMeasure) (.of_compactSpace _)).const_mul (a m)
  have h₂ (x y : Site) (_ : y ∈ S) := (integrable_finsetSum _ (h₁ x y)).const_mul (E x y)
  unfold layer
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ (h₂ x)]
  refine sum_eq_zero fun x _ => ?_
  rw [integral_finsetSum _ (h₂ x)]
  refine sum_eq_zero fun y _ => ?_
  rw [integral_const_mul, integral_finsetSum _ (h₁ x y)]
  simp only [integral_const_mul, mean_doublet hr, ← sum_mul, ha.sum_zero hK, zero_mul, mul_zero]

theorem overlap_sum (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R K : ℕ)
    (p : ℤ) {B : ℕ} (S : Fin B → Finset Site) (w : Fin B → ℕ)
    (E : Fin B → Site → Site → ℝ) (a : ℤ → ℝ) (σ : SpinConfiguration N) :
    overlap i j ν R K p S w E a σ = ∑ l, layer i j ν R K p (S l) (w l) (E l) a σ := rfl

theorem mean_overlap {B : ℕ} {S : Fin B → Finset Site} {w : Fin B → ℕ}
    {E : Fin B → Site → Site → ℝ} (hr : IsReflectionPositiveState ν.toMeasure)
    (ha : Shift K b a) (hK : 0 < K) :
    ∫ σ, overlap i j ν R K p S w E a σ ∂ν.toMeasure = 0 := by
  simp only [overlap_sum]
  rw [integral_finsetSum _ fun l _ => layer_continuous.integrable_of_hasCompactSupport
    (.of_compactSpace _)]
  exact sum_eq_zero fun _ _ => mean_layer hr ha hK

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror
end
