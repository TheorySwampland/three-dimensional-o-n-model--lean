module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed.Contract

/-! Linearity at a magnetic target. Every transverse direction lies on a line
through a pair of opposite unit directions, including the zero direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Selector
open Selector.Circle (skew skew_bounds look)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {L R : ℕ} {p : Space} {ε : ℝ} {f g u : Fin N → ℝ} {a : Fin 3} {t : ℝ}
  {W : ℕ → List (Label N)}

/-- The coordinates outside the distinguished axis need only be a linear combination
with sum of coefficients one. -/
def Blend (i : Fin N) (g u : Fin N → ℝ) (t : ℝ) :=
  ∀ c, c ≠ i → g c = (1 - t) * u c + t * (-u) c

theorem blend_exists (hij : i ≠ j) (g : Fin N → ℝ) :
    ∃ u : Fin N → ℝ, ∃ t : ℝ, (∑ c ∈ Finset.univ.erase i, u c ^ 2 = 1) ∧ Blend i g u t := by
  let r := ∑ c ∈ Finset.univ.erase i, g c ^ 2
  have hr : 0 ≤ r := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hr.eq_or_lt with h0 | hp
  · refine ⟨Duration.direction j true,1/2,Duration.direction_unit hij true,fun c hc => ?_⟩
    have h1 : g c ^ 2 ≤ r := Finset.single_le_sum (f := fun c => g c ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_erase.mpr ⟨hc,Finset.mem_univ _⟩)
    have h2 : g c = 0 := by nlinarith
    rw [h2,Pi.neg_apply]
    ring
  · refine ⟨fun c => g c / √r,(1 - √r)/2,?_,fun c _ => ?_⟩
    · simp only [div_pow,← Finset.sum_div,Real.sq_sqrt hr]
      exact div_self hp.ne'
    · rw [Pi.neg_apply]
      have h1 := (Real.sqrt_pos.mpr hp).ne'
      field_simp
      ring

theorem Blend.skew (h : Blend i g u t) (f : Fin N → ℝ) :
    Circle.skew i f g = (1 - t) * Circle.skew i f u + t * Circle.skew i f (-u) := by
  have he : ∑ c ∈ Finset.univ.erase i, f c * g c =
      (1 - t) * (∑ c ∈ Finset.univ.erase i, f c * u c) +
        t * (∑ c ∈ Finset.univ.erase i, f c * (-u) c) := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c hc => by rw [h c (Finset.ne_of_mem_erase hc)]; ring
  rw [Circle.skew,Circle.skew,Circle.skew,he]
  ring

theorem Blend.value (h : Blend i g u t) (x : Site) (σ : SpinConfiguration N) :
    (leg g x).value i j ν R σ = ((1 - t : ℝ) : ℂ) * (leg u x).value i j ν R σ +
      (t : ℂ) * (leg (-u) x).value i j ν R σ := by
  have he (c) : Circle.null i g c = ((1 - t : ℝ) : ℂ) * Circle.null i u c +
      (t : ℂ) * Circle.null i (-u) c := by
    by_cases hc : c = i
    · simp [Circle.null,hc]
    · simp only [Circle.null,ite_eq_right hc,h c hc]
      push_cast
      ring
  simp only [leg,Label.value,Bool.false_eq_true,ite_false,look,he,add_mul,Finset.sum_add_distrib,
    mul_assoc,← Finset.mul_sum,add_div,mul_div_assoc]

theorem Blend.mean (h : Blend i g u t) (x : Site) (V : List (Label N)) :
    Mixed.mean i j ν R (leg g x :: V) =
      (1 - t) * Mixed.mean i j ν R (leg u x :: V) + t * Mixed.mean i j ν R (leg (-u) x :: V) := by
  have he (σ : SpinConfiguration N) : Mixed.value i j ν R (leg g x :: V) σ =
      ((1-t : ℝ) : ℂ) * Mixed.value i j ν R (leg u x :: V) σ +
      (t : ℂ) * Mixed.value i j ν R (leg (-u) x :: V) σ := by
    rw [value_cons,h.value,add_mul,mul_assoc,mul_assoc,← value_cons,← value_cons]
  simp only [Mixed.mean,he]
  rw [integral_add,integral_const_mul,integral_const_mul,Complex.add_re,Complex.re_ofReal_mul,
    Complex.re_ofReal_mul]
  · exact (continuous_const.mul (continuous_value _)).integrable_of_hasCompactSupport (.of_compactSpace _)
  · exact (continuous_const.mul (continuous_value _)).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem Blend.defect (h : Blend i g u t) (w : Site →₀ ℝ) (x : Site) (V : List (Label N)) :
    Mixed.defect i j ν R false f g w x V =
      (1 - t) * Mixed.defect i j ν R false f u w x V +
        t * Mixed.defect i j ν R false f (-u) w x V := by
  have hp : probe i j ν R f (leg g x :: V) w =
      (1 - t) * probe i j ν R f (leg u x :: V) w + t * probe i j ν R f (leg (-u) x :: V) w := by
    simp only [probe_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    have he (v) : Mixed.mean i j ν R (leg f y :: leg v x :: V) =
        Mixed.mean i j ν R (leg v x :: leg f y :: V) := mean_perm (List.Perm.swap _ _ _)
    rw [he,he,he,h.mean]
    ring
  simp only [leg] at hp
  simp only [Mixed.defect,multiplier,relic,Bool.false_eq_true,ite_false,hp,h.skew]
  ring

/-- The contraction law in any remaining word separated along one axis. -/
theorem Context.contract (H : Context i j β ν)
    (hf : ∑ c ∈ Finset.univ.erase i, f c ^ 2 ≤ 1)
    {b : Bool} (hg : b = true → ∑ c ∈ Finset.univ.erase i, g c ^ 2 = 1)
    (hε : 0 < ε) (hp : ‖p‖ + 41 * ε < L) (hW : Outside i p a ε W) :
    Tendsto (fun R => defect i j ν R b f g (shell L ε p R) (corner R p) (W R)) atTop (𝓝 0) := by
  cases b
  · obtain ⟨u,t,hu,h⟩ := blend_exists H.ne g
    have hnu : ∑ c ∈ Finset.univ.erase i, (-u) c ^ 2 = 1 := by simpa only [Pi.neg_apply,neg_sq] using hu
    exact (combine (H.contract_unit hf hu false hε hp hW) (H.contract_unit hf hnu false hε hp hW) t).congr
      fun R => (h.defect _ _ _).symm
  · exact H.contract_unit hf (hg rfl) true hε hp hW


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
