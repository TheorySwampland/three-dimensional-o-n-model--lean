module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Repeat.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Repeat.Layer

/-! # The variation of the stress on the middle layer -/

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

/-- Moving the first integration from an outer layer to an inner
layer leaves the local tensor variation on the middle layer. -/
theorem difference (hj : PointSource.Joint ν Y H) (ht : StressLaw H τ)
    (l : Fin m → ι) (hy : Function.Injective y) (hV : ContDiff ℝ ∞ V) (hv : Killing V)
    {i : Fin m} (hf : Isolates y i f) (hg : Isolates y i g) (hk : Isolates y i k)
    (h : Surrounds f g) (h' : Surrounds g k) (x : Point 2) :
    line H τ l y W g V f x - line H τ l y W g V k x =
      ∑ a, ∑ b, weight W g x a b / 2 *
        tensorAction H τ (Fin.cons (τ (a,b)) l) (Fin.cons x y) V 0 (Insertion.pair (a,b)) := by
  by_cases hx : x ∈ tsupport (fderiv ℝ g)
  · have hi := prepend hy hg.flat hx
    have hd := shell_difference hf hk h h' hx
    rw [line,line,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← mul_sub,← charge_sub hj hi hV hf.smooth hf.compact (h.right.flat hf.flat hx)
      hk.smooth hk.compact (h'.left.flat hk.flat hx)]
    exact congrArg (_ * ·) (ht (Fin.cons (τ (a,b)) l) 0 (a,b) (Fin.cons_zero _ _)
      hi hV hv hd.smooth hd.compact hd.here hd.there)
  simp [line,vanishes W hx]

theorem commutator (hj : PointSource.Joint ν Y H) (hn : Tendsto n atTop atTop)
    (ht : StressLaw H τ) (l : Fin m → ι) (hy : Function.Injective y)
    (hV : ContDiff ℝ ∞ V) (hv : Killing V) (hW : ContDiff ℝ ∞ W)
    {i : Fin m} (hf : Isolates y i f) (hg : Isolates y i g) (hk : Isolates y i k)
    (h : Surrounds f g) (h' : Surrounds g k) :
    (∫ x, line H τ l y V f W g x) - (∫ x, line H τ l y W g V k x) =
      ∫ x, ∑ a, ∑ b, weight W g x a b / 2 *
        tensorAction H τ (Fin.cons (τ (a,b)) l) (Fin.cons x y) V 0 (Insertion.pair (a,b)) := by
  have hi := line_integrable (τ := τ) (l := l) hj hy hW hg.smooth hg.compact hg.flat
    hV hf.smooth hf.compact hf.flat h.right
  have hi' := line_integrable (τ := τ) (l := l) hj hy hW hg.smooth hg.compact hg.flat
    hV hk.smooth hk.compact hk.flat h'.left
  rw [exchange hj hn l hy hV hf.smooth hf.compact hf.flat hW hg.smooth hg.compact hg.flat
    h.left h.right,← integral_sub hi hi']
  exact integral_congr_ae (ae_of_all _ fun _ => difference hj ht l hy hV hv hf hg hk h h' _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Repeat
end
