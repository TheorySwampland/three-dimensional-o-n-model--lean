module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Coupling.Sphere
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange.TableRadius
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Slope
import Mathlib.Tactic.LinearCombination

/-! Choose the shares and the phases of two planes at all sites. The product law of the
spins does not change. After integration of the phases, the exchange weight is a
product of two partition functions of the angles, critical-state/work/moderate.md,
section seven, item 2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Coupling

open MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (exchange)
open Large.Plane (charge)
open Exchange (edgeTable tableRatio)
open QuantumFieldTheory.SpinField.Critical
open scoped InnerProductSpace ComplexConjugate unitInterval

variable {N : ℕ+} {a b c d : Fin N}

section Site

theorem inner_vector (h : a ≠ b) (x y : SpinSpace N) :
    ⟪x,y⟫_ℝ = ⟪Charge.transverse a b x, Charge.transverse a b y⟫_ℝ +
      (Charge.planar a b x * conj (Charge.planar a b y)).re := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Charge.sum_residual h]
  congr 1
  simp [Charge.planar, mul_comm]

theorem inner_blend (h : Distinct a b c d) (x y : SpinSpace N) (z w z' w' : ℂ) :
    ⟪blend a b c d x z w, blend a b c d y z' w'⟫_ℝ = ⟪x,y⟫_ℝ -
      (Charge.planar a b x * conj (Charge.planar a b y)).re -
      (Charge.planar c d x * conj (Charge.planar c d y)).re +
      (z * conj z').re + (w * conj w').re := by
  have hp (x : SpinSpace N) (z : ℂ) : Charge.planar c d
      (Charge.assemble a b (Charge.transverse a b x) z) = Charge.planar c d x := by
    rw [Charge.planar, Charge.planar, Charge.assemble_other _ _ _ _ _ h.ac.symm h.bc.symm,
      Charge.assemble_other _ _ _ _ _ h.ad.symm h.bd.symm]
    rfl
  have h1 := inner_vector h.cd (blend a b c d x z w) (blend a b c d y z' w')
  have h2 := inner_vector h.cd (Charge.assemble a b (Charge.transverse a b x) z)
    (Charge.assemble a b (Charge.transverse a b y) z')
  have h3 := inner_vector h.ab (Charge.assemble a b (Charge.transverse a b x) z)
    (Charge.assemble a b (Charge.transverse a b y) z')
  have h4 := inner_vector h.ab x y
  rw [planar_blend_second h, planar_blend_second h, blend, blend, Charge.transverse_assemble,
    Charge.transverse_assemble] at h1
  rw [hp, hp] at h2
  rw [Charge.transverse_assemble, Charge.transverse_assemble, Charge.planar_assemble h.ab,
    Charge.planar_assemble h.ab] at h3
  rw [blend, blend]
  linarith

theorem planePolar_inner (x y : Circle) (p q : ℝ) :
    (Charge.planePolar (x,p) * conj (Charge.planePolar (y,q))).re = √p * √q * XY.re (x / y) := by
  rw [Charge.planePolar, Charge.planePolar, map_mul, Complex.conj_ofReal, mul_mul_mul_comm,
    ← Complex.ofReal_mul, Complex.re_ofReal_mul, div_eq_mul_inv]
  simp only [XY.re, Circle.coe_mul, Circle.coe_inv_eq_conj]

/-- The squared length of the projection to both planes. -/
def both (a b c d : Fin N) (s : Spin N) : ℝ := planar a b s + planar c d s

theorem norm_planar (a b : Fin N) (x : SpinSpace N) : ‖Charge.planar a b x‖ ^ 2 = x a ^ 2 + x b ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [Charge.planar, sq]

theorem total_eq (s : Spin N) : total a b c d s.val = both a b c d s := by
  rw [total, norm_planar, norm_planar]
  rfl

theorem both_nonneg (s : Spin N) : 0 ≤ both a b c d s := total_eq s ▸ total_nonneg _

theorem both_le_one (h : Distinct a b c d) (s : Spin N) : both a b c d s ≤ 1 := by
  have h1 := norm_blend h s.val 0 0
  rw [norm_eq_of_mem_sphere] at h1
  have h2 : ‖Charge.planar a b s.val‖ ^ 2 + ‖Charge.planar c d s.val‖ ^ 2 = both a b c d s := total_eq s
  rw [h2, norm_zero] at h1
  linarith [sq_nonneg ‖blend a b c d s.val 0 0‖]

theorem planar_share_first (h : Distinct a b c d) (s : Spin N) (q : I × Circle × Circle) :
    planar a b (share h (s,q)) = both a b c d s * q.1.val := by
  have h1 := norm_planar a b (deal a b c d s.val q)
  rw [deal, planar_blend_first h, norm_planePolar _ (mul_nonneg (total_nonneg _) q.1.property.1),
    total_eq] at h1
  rw [h1, ← total_eq]
  rfl

theorem planar_share_second (h : Distinct a b c d) (s : Spin N) (q : I × Circle × Circle) :
    planar c d (share h (s,q)) = both a b c d s * (1 - q.1.val) := by
  have h1 := norm_planar c d (deal a b c d s.val q)
  rw [deal, planar_blend_second h, norm_planePolar _
    (mul_nonneg (total_nonneg _) (sub_nonneg.mpr q.1.property.2)), total_eq] at h1
  rw [h1, ← total_eq]
  rfl

/-- The part of a scalar product outside the two planes. -/
def outer (a b c d : Fin N) (s t : Spin N) : ℝ :=
  ⟪s.val,t.val⟫_ℝ - (Charge.planar a b s.val * conj (Charge.planar a b t.val)).re -
    (Charge.planar c d s.val * conj (Charge.planar c d t.val)).re

theorem inner_share (h : Distinct a b c d) (s t : Spin N) (p q : I × Circle × Circle) :
    ⟪(share h (s,p)).val,(share h (t,q)).val⟫_ℝ = outer a b c d s t +
      √(both a b c d s * p.1.val) * √(both a b c d t * q.1.val) * XY.re (p.2.1 / q.2.1) +
      √(both a b c d s * (1 - p.1.val)) * √(both a b c d t * (1 - q.1.val)) *
        XY.re (p.2.2 / q.2.2) := by
  change ⟪deal a b c d s.val p, deal a b c d t.val q⟫_ℝ = _
  rw [deal, deal, inner_blend h, planePolar_inner, planePolar_inner, total_eq, total_eq, outer]

end Site

section Field

variable {V E : Type} [Fintype V] [Fintype E]

/-- The law of the shares and of the phases in both planes. -/
abbrev mixLaw (V : Type) [Fintype V] : Measure ((V → I) × (V → Circle) × (V → Circle)) :=
  volume.prod ((XY.product V).prod (XY.product V))

/-- Choose the shares and the phases at all sites. -/
def mix (h : Distinct a b c d) (p : (V → Spin N) × (V → I) × (V → Circle) × (V → Circle)) :
    V → Spin N := fun i => share h (p.1 i, p.2.1 i, p.2.2.1 i, p.2.2.2 i)

omit [Fintype V] in
theorem continuous_mix (h : Distinct a b c d) : Continuous (mix (V := V) h) :=
  continuous_pi fun i => (continuous_share h).comp (by fun_prop)

theorem mix_preserving (h : Distinct a b c d) :
    MeasurePreserving (mix (V := V) h) ((prior V N).prod (mixLaw V)) (prior V N) := by
  have hs : SigmaFinite (prior V N) := inferInstance
  have hf : SFinite (prior V N) := @instSFiniteOfSigmaFinite _ _ _ hs
  have h1 := measurePreserving_pi (fun _ : V => (sphereLaw N).prod dealLaw) (fun _ => sphereLaw N)
    (f := fun _ => share h) fun _ => share_preserving h
  have h2 := (measurePreserving_arrowProdEquivProdArrow _ _ V (fun _ => sphereLaw N)
    fun _ => dealLaw).symm _
  have h3 := (measurePreserving_arrowProdEquivProdArrow _ _ V (fun _ => (volume : Measure I))
    fun _ => XY.uniform.prod XY.uniform).symm _
  have h4 := (measurePreserving_arrowProdEquivProdArrow _ _ V (fun _ => XY.uniform)
    fun _ => XY.uniform).symm _
  exact h1.comp (h2.comp ((MeasurePreserving.id (prior V N)).prod
    (h3.comp ((MeasurePreserving.id (volume : Measure (V → I))).prod h4))))

theorem integral_mix (h : Distinct a b c d) {F : (V → Spin N) → ℝ} (hF : Continuous F) :
    ∫ η, F η ∂prior V N = ∫ η, (∫ s, ∫ z, F (mix h (η,s,z))
      ∂(XY.product V).prod (XY.product V)) ∂prior V N := by
  have hs : SigmaFinite (prior V N) := inferInstance
  have hf : SFinite (prior V N) := @instSFiniteOfSigmaFinite _ _ _ hs
  have hc : Continuous fun p => F (mix h p) := hF.comp (continuous_mix h)
  have h0 : ∫ η, F η ∂prior V N = ∫ p, F (mix h p) ∂(prior V N).prod (mixLaw V) := by
    conv_lhs => rw [← (mix_preserving h).map_eq]
    exact integral_map (continuous_mix h).measurable.aemeasurable hF.aestronglyMeasurable
  rw [h0, integral_prod _ (hc.integrable_of_hasCompactSupport (.of_compactSpace _))]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  have h1 : Continuous fun q : (V → I) × (V → Circle) × (V → Circle) => F (mix h (η,q)) :=
    hc.comp (continuous_const.prodMk continuous_id)
  exact integral_prod (fun q : (V → I) × (V → Circle) × (V → Circle) => F (mix h (η,q)))
    (h1.integrable_of_hasCompactSupport (.of_compactSpace _))

variable (u v : E → V) (J : E → ℝ)

/-- The squared radii of the first plane for a table of shares. -/
def first (a b c d : Fin N) (η : V → Spin N) (s : V → I) (i : V) : ℝ :=
  both a b c d (η i) * (s i).val

/-- The partition function of the angles for a table of squared radii. -/
def tableSum (x : V → ℝ) : ℝ := XY.partition (charge u v) (edgeTable u v J x) 1

/-- The exchange weight after integration of the phases. -/
def shareWeight (a b c d : Fin N) (η : V → Spin N) (s : V → I) : ℝ :=
  Real.exp (∑ e, J e * outer a b c d (η (u e)) (η (v e))) *
    (tableSum u v J (first a b c d η s) * tableSum u v J (first a b c d η fun i => unitInterval.symm (s i)))

theorem exp_exchange_mix (h : Distinct a b c d) (η : V → Spin N) (s : V → I)
    (z : (V → Circle) × (V → Circle)) : Real.exp (exchange u v J (mix h (η,s,z))) =
      Real.exp (∑ e, J e * outer a b c d (η (u e)) (η (v e))) *
        (XY.angleWeight (charge u v) (edgeTable u v J (first a b c d η s)) 1 z.1 *
          XY.angleWeight (charge u v) (edgeTable u v J
            (first a b c d η fun i => unitInterval.symm (s i))) 1 z.2) := by
  rw [XY.angleWeight, XY.angleWeight, ← Real.exp_add, ← Real.exp_add]
  refine congrArg Real.exp ?_
  simp only [exchange, mix, inner_share h, Fintype.sum_sum_type, edgeTable, Sum.elim_inl,
    Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Pi.one_apply, mul_one,
    Large.Plane.charge_edge, first, unitInterval.coe_symm_eq, mul_add, Finset.sum_add_distrib,
    mul_assoc, add_assoc]

theorem integral_exchange_mix (h : Distinct a b c d) (η : V → Spin N) (s : V → I) :
    ∫ z, Real.exp (exchange u v J (mix h (η,s,z))) ∂(XY.product V).prod (XY.product V) =
      shareWeight u v J a b c d η s := by
  simp only [exp_exchange_mix u v J h, integral_const_mul]
  rw [integral_prod_mul]
  rfl

end Field

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Coupling
end
