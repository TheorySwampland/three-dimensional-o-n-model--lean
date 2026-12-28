module

public import ONModel3D.StatisticalMechanics.Cylinder.High.Record
public import ONModel3D.StatisticalMechanics.Cylinder.Periodic.Insert
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Closed
import Mathlib.Tactic

/-! A positive real kernel on an even ring. Two diametrically opposite marks see
the square of the half-period kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.High

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N L b d : ℕ+} {β ρ m δ h ε : ℝ}

open FixedCenter.Large.Cylinder

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [SecondCountableTopology Y] [T2Space Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] {K : C(Y × Y, ℝ)} {r : ℕ}

theorem integral_ring (μ : Measure Y) [IsProbabilityMeasure μ] (K : C(Y × Y, ℝ))
    (hs : Hermitian K) (j : ℕ) (F : C(Y × Y, ℝ)) :
    (∫ s : Fin (j+j+2) → Y, F (s 0, s (Periodic.mark j j).succ) *
      (∏ i, K (s i, s (i+1))) ∂Measure.pi (fun _ => μ)) =
      ∫ x, ∫ y, F (x,y) * power μ K j (x,y) ^ 2 ∂μ ∂μ := by
  let K' : C(Y × Y, ℂ) := ⟨fun z => K z, Complex.continuous_ofReal.comp K.continuous⟩
  let F' : C(Y × Y, ℂ) := ⟨fun z => F z, Complex.continuous_ofReal.comp F.continuous⟩
  have hp := power_ofReal (K := K) (L := K') (ρ := μ) (fun _ => rfl) j
  have ht (x y : Y) : power μ K j (y,x) = power μ K j (x,y) :=
    hs.comp_power j x y
  apply Complex.ofReal_injective
  simp_rw [← integral_complex_ofReal, Complex.ofReal_mul, Complex.ofReal_prod]
  refine (Periodic.insert_ring K' μ j j F').trans ?_
  refine integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun y => ?_))
  dsimp only
  rw [hp, hp, ht, mul_assoc, Complex.ofReal_pow, sq]
  rfl

theorem power_pos (μ : Measure Y) [IsProbabilityMeasure μ] {K : C(Y × Y, ℝ)}
    (hK : ∀ z, 0 < K z) (n : ℕ) (z : Y × Y) : 0 < power μ K n z := by
  induction n generalizing z with
  | zero => exact hK z
  | succ n ih =>
    rcases z with ⟨x,y⟩
    rw [power_succ, comp_apply]
    have hc : Continuous (fun t => K (x,t) * power μ K n (t,y)) :=
      (K.continuous.comp (continuous_const.prodMk continuous_id)).mul
        ((power μ K n).continuous.comp (continuous_id.prodMk continuous_const))
    have hp (t : Y) : 0 < K (x,t) * power μ K n (t,y) := mul_pos (hK _) (ih _)
    rw [integral_pos_iff_support_of_nonneg (fun t => (hp t).le)
      (integrable_of_continuous μ hc)]
    rw [Set.eq_univ_of_forall (s := Function.support _) (fun t => (hp t).ne'), measure_univ]
    exact zero_lt_one

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.High
end
