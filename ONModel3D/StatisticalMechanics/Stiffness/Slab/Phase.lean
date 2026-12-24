module

public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Leg
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Tower
import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Increase
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Neutral

/-! Turning the field legs by real angles does not increase the partition
function. The angles in the plane are integrated at fixed values of all other
coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab

open MeasureTheory PhaseDiagram LeeYang
open FixedCenter.Large.Plane
open QuantumFieldTheory.SpinField.Critical.Charge
open LayerBridge.Capacity (exchange)

variable {I E K : Type} [Fintype I] [Fintype E] [Fintype K] {N : ℕ+} {i j : Fin N}
  {u v : E → I} {J : E → ℝ} {κ : K → I} {g : K → ℝ}


/-- The weight with every leg turned by a real angle. -/
def phaseWeight (i j : Fin N) (u v : E → I) (J : E → ℝ) (κ : K → I) (g α : K → ℝ)
    (σ : I → Spin N) : ℝ :=
  Real.exp (exchange u v J σ + ∑ k, g k * (Real.cos (α k) * (σ (κ k)).val i -
    Real.sin (α k) * (σ (κ k)).val j))

omit [Fintype I] in
theorem continuous_phaseWeight (α : K → ℝ) :
    Continuous (phaseWeight (N := N) i j u v J κ g α) := by
  have hx (x : I) (c : Fin N) : Continuous fun σ : I → Spin N => (σ x).val c :=
    (EuclideanSpace.proj c).continuous.comp (continuous_subtypeVal.comp (continuous_apply x))
  exact ((continuous_exchange u v J).add (continuous_finsetSum _ fun k _ =>
    continuous_const.mul ((continuous_const.mul (hx _ i)).sub (continuous_const.mul (hx _ j))))).rexp

/-- The characters read by the edges and the legs. -/
def legCharge (u v : E → I) (κ : K → I) : E ⊕ K → XY.Charge I :=
  Sum.elim (fun e => XY.evaluation (u e) / XY.evaluation (v e)) (fun k => XY.evaluation (κ k))

omit [Fintype I] in
theorem phaseWeight_place (hij : i ≠ j) (α : K → ℝ) (σ : I → Spin N) (x : I → Circle) :
    phaseWeight i j u v J κ g α (place hij σ x) = Real.exp (visibleExchange i j u v J σ) *
      XY.angleWeight (legCharge u v κ) (Sum.elim
        (fun e => J e * (radius i j (σ (u e)) * radius i j (σ (v e))))
        (fun k => g k * radius i j (σ (κ k)))) (Sum.elim 1 fun k => Circle.exp (α k)) x := by
  have he (e : E) : inner ℝ (place hij σ x (u e)).val (place hij σ x (v e)).val =
      inner ℝ (spinProj i j (σ (u e))).val (spinProj i j (σ (v e))).val +
        radius i j (σ (u e)) * radius i j (σ (v e)) * XY.re (x (u e) / x (v e)) := by
    rw [place, place, inner_joinSpin, XY.re, Circle.coe_div, div_eq_mul_inv,
      ← Circle.coe_inv, Circle.coe_inv_eq_conj]
    rfl
  have hk (k : K) : XY.re (x (κ k) * Circle.exp (α k)) =
      Real.cos (α k) * XY.re (x (κ k)) - Real.sin (α k) * XY.im (x (κ k)) := by
    simp only [XY.re, XY.im, Circle.coe_mul, Circle.coe_exp, Complex.mul_re,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    ring
  rw [phaseWeight, XY.angleWeight, ← Real.exp_add]
  refine congrArg Real.exp ?_
  have h1 (e : E) : (legCharge u v κ (.inl e)) x = x (u e) / x (v e) := rfl
  have h2 (k : K) : (legCharge u v κ (.inr k)) x = x (κ k) := rfl
  simp only [exchange, he, Fintype.sum_sum_type, h1, h2, Sum.elim_inl, Sum.elim_inr, Pi.one_apply,
    mul_one, hk, visibleExchange, place_first, place_second, mul_add, Finset.sum_add_distrib,
    add_assoc]
  refine congrArg (_ + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun e _ => by ring)
    (Finset.sum_congr rfl fun k _ => by ring))

/-- Real angles do not increase the partition function. -/
theorem integral_phase_le (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hg : ∀ k, 0 ≤ g k) (α : K → ℝ) :
    (∫ σ, phaseWeight i j u v J κ g α σ ∂prior I N) ≤
      ∫ σ, phaseWeight i j u v J κ g 0 σ ∂prior I N := by
  have hI (α : K → ℝ) : (∫ σ, phaseWeight i j u v J κ g α σ ∂prior I N) =
      ∫ ω, ∫ x, phaseWeight i j u v J κ g α (joined I hij (ω,x)) ∂XY.product I ∂discProduct i j I :=
    integral_joined I hij (continuous_phaseWeight α)
  have hc (α : K → ℝ) : Continuous fun ω => ∫ x, phaseWeight i j u v J κ g α (joined I hij (ω,x))
      ∂XY.product I := by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := XY.product I)
        (f := fun ω x => phaseWeight i j u v J κ g α (joined I hij (ω,x)))
        ((continuous_phaseWeight α).comp (continuous_joined I hij)) isCompact_univ
  rw [hI, hI]
  refine integral_mono ((hc α).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hc 0).integrable_of_hasCompactSupport (.of_compactSpace _)) fun ω => ?_
  let σ := joined I hij (ω,1)
  have hj (x : I → Circle) : joined I hij (ω,x) = place hij σ x := (place_joined hij ω 1 x).symm
  simp only [hj, phaseWeight_place, integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
  have h0 : (Sum.elim (1 : E → Circle) fun k : K => Circle.exp ((0 : K → ℝ) k)) =
      (1 : E ⊕ K → Circle) := by
    funext k
    cases k <;> simp
  rw [h0]
  refine LayerBridge.Twist.partition_le _ (fun k => ?_) _
  cases k with
  | inl e => exact mul_nonneg (hJ e) (mul_nonneg (radius_nonneg _) (radius_nonneg _))
  | inr k => exact mul_nonneg (hg k) (radius_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab
end
