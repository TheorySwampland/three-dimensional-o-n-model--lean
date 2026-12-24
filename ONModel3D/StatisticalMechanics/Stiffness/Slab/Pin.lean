module

public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Pair
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Split
public import ONModel3D.StatisticalMechanics.BondTransform
import all ONModel3D.StatisticalMechanics.FixedCenter.Pin
import ONModel3D.StatisticalMechanics.FixedCenter.Concentration

/-! An increasing field on a set of sites fixes their spins to the axis. The
relative weight of an imaginary rotation is at most its value with fixed
spins, and the transverse two-point function is at least its value there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab

open MeasureTheory PhaseDiagram LeeYang Filter
open FixedCenter (poleSpin poleSpin_apply)
open scoped Topology

variable {I E P K : Type} [Fintype I] [Fintype E] [Fintype P] [Fintype K] {N : ℕ+} {i j : Fin N}
  {u v : E → I} {J : E → ℝ} {h : I → ℝ}


/-- The configuration with all spins of the second part on the axis. -/
def pinned (e : K ⊕ P ≃ I) (i : Fin N) (ζ : K → Spin N) : I → Spin N :=
  joinSpins N e (ζ, fun _ => poleSpin i)

/-- The mean of a reading when the second part is fixed. -/
def pinnedMean (e : K ⊕ P ≃ I) (i : Fin N) (H F : (I → Spin N) → ℝ) : ℝ :=
  (∫ ζ, F (pinned e i ζ) * Real.exp (H (pinned e i ζ)) ∂prior K N) /
    ∫ ζ, Real.exp (H (pinned e i ζ)) ∂prior K N

omit [Fintype I] [Fintype P] [Fintype K] in
theorem continuous_joinSpins (e : K ⊕ P ≃ I) :
    Continuous fun p : (P → Spin N) × (K → Spin N) => joinSpins N e (p.2, p.1) := by
  refine continuous_pi fun x => ?_
  obtain ⟨y, rfl⟩ := e.surjective x
  cases y with
  | inl k =>
    simp only [joinSpins_left]
    exact (continuous_apply k).comp continuous_snd
  | inr p =>
    simp only [joinSpins_right]
    exact (continuous_apply p).comp continuous_fst

/-- The limit of an infinitely strong field on the second part. -/
theorem tendsto_pinned (e : K ⊕ P ≃ I) (i : Fin N) {H F : (I → Spin N) → ℝ} (hH : Continuous H)
    (hF : Continuous F) :
    Tendsto (fun t : ℝ => mean (fun σ => H σ + t * ∑ p, (σ (e (.inr p))).val i) F) atTop
      (𝓝 (pinnedMean e i H F)) := by
  let S (η : P → Spin N) : ℝ := ∑ p, (η p).val i
  let a (G : (I → Spin N) → ℝ) (η : P → Spin N) : ℝ :=
    ∫ ζ, G (joinSpins N e (ζ,η)) * Real.exp (H (joinSpins N e (ζ,η))) ∂prior K N
  have hx (p : P) : Continuous fun η : P → Spin N => (η p).val i :=
    (EuclideanSpace.proj i).continuous.comp (continuous_subtypeVal.comp (continuous_apply p))
  have hS : Continuous S := continuous_finsetSum _ fun p _ => hx p
  have ha {G : (I → Spin N) → ℝ} (hG : Continuous G) : Continuous (a G) := by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := prior K N)
        (f := fun η ζ => G (joinSpins N e (ζ,η)) * Real.exp (H (joinSpins N e (ζ,η))))
        ((hG.mul hH.rexp).comp (continuous_joinSpins e)) isCompact_univ
  have : (prior P N).IsOpenPosMeasure := Measure.pi.isOpenPosMeasure (fun _ : P => sphereLaw N)
  have hle (s : Spin N) : s.val i ≤ 1 := by
    have h := FixedCenter.height_le i s
    rwa [poleSpin_apply] at h
  have hlim {G : (I → Spin N) → ℝ} (hG : Continuous G) :
      Tendsto (fun t : ℝ => ∫ η, a G η ∂(prior P N).tilted fun η => t * S η) atTop
        (𝓝 (a G fun _ => poleSpin i)) := by
    refine FixedCenter.tendsto_tilted_of_max (x := fun _ => poleSpin i) (prior P N) hS (ha hG)
      (fun η => ?_) fun η hη => ?_
    · refine Finset.sum_le_sum fun p _ => ?_
      rw [poleSpin_apply]
      exact hle _
    · have h1 : ∀ p ∈ Finset.univ, (η p).val i = (poleSpin i).val i :=
        (Finset.sum_eq_sum_iff_of_le fun p _ => by
          rw [poleSpin_apply]
          exact hle _).mp hη
      rw [show η = fun _ => poleSpin i from
        funext fun p => FixedCenter.pole_of_max i _ (h1 p (Finset.mem_univ p))]
  have hq (G : (I → Spin N) → ℝ) (hG : Continuous G) (t : ℝ) :
      (∫ η, a G η ∂(prior P N).tilted fun η => t * S η) =
        (∫ σ, G σ * Real.exp (H σ + t * ∑ p, (σ (e (.inr p))).val i) ∂prior I N) /
          ∫ η, Real.exp (t * S η) ∂prior P N := by
    have hc : Continuous fun σ : I → Spin N =>
        G σ * Real.exp (H σ + t * ∑ p, (σ (e (.inr p))).val i) := by
      refine hG.mul (hH.add (continuous_const.mul (continuous_finsetSum _ fun p _ => ?_))).rexp
      exact (EuclideanSpace.proj i).continuous.comp
        (continuous_subtypeVal.comp (continuous_apply _))
    rw [integral_joinSpins e (hc.integrable_of_hasCompactSupport (.of_compactSpace _)),
      integral_tilted, ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun η => ?_)
    simp only [joinSpins_right, Real.exp_add, smul_eq_mul, a, ← mul_assoc, integral_mul_const, S]
    ring
  have h1 (t : ℝ) : mean (fun σ => H σ + t * ∑ p, (σ (e (.inr p))).val i) F =
      (∫ η, a F η ∂(prior P N).tilted fun η => t * S η) /
        ∫ η, a (fun _ => 1) η ∂(prior P N).tilted fun η => t * S η := by
    have hz : 0 < ∫ η, Real.exp (t * S η) ∂prior P N := integral_exp_pos
      ((hS.const_mul t).rexp.integrable_of_hasCompactSupport (.of_compactSpace _))
    rw [hq F hF, hq _ continuous_const, div_div_div_cancel_right₀ hz.ne']
    simp only [one_mul]
    rfl
  have hne : a (fun _ => 1) (fun _ => poleSpin i) ≠ 0 := by
    simp only [a, one_mul]
    exact (integral_exp_pos ((hH.comp ((continuous_joinSpins e).comp
      (continuous_const.prodMk continuous_id))).rexp.integrable_of_hasCompactSupport
        (.of_compactSpace _))).ne'
  simp only [h1]
  refine ((hlim hF).div (hlim continuous_const) hne).trans_eq ?_
  simp only [a, one_mul]
  rfl

/-- The field of strength `t` on the second part. -/
theorem act_pin (e : K ⊕ P ≃ I) (t : ℝ) :
    act (N := N) i u v J (fun x => h x + t * Sum.elim (fun _ => 0) (fun _ => 1) (e.symm x)) =
      fun σ => act i u v J h σ + t * ∑ p, (σ (e (.inr p))).val i := by
  rw [act_add]
  funext σ
  refine congrArg₂ (· + ·) rfl (congrArg (t * ·) ?_)
  rw [projection, ← e.sum_comp, Fintype.sum_sum_type]
  simp

omit [Fintype I] [Fintype P] [Fintype K] in
private theorem pin_nonneg (e : K ⊕ P ≃ I) (x : I) :
    (0:ℝ) ≤ Sum.elim (fun _ => 0) (fun _ => 1) (e.symm x) := by
  cases e.symm x <;> simp

/-- Fixing spins increases the relative weight of an imaginary rotation. -/
theorem twist_le_pinned (h3 : 3 ≤ N.val) (h4 : N.val ≤ 4) (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e)
    (hh : ∀ x, 0 ≤ h x) (e : K ⊕ P ≃ I) (t : E → ℝ) :
    mean (act i u v J h) (fun σ => (Complex.exp (FixedCenter.Large.twist u v J i j t σ)).re) ≤
      pinnedMean e i (act i u v J h)
        (fun σ => (Complex.exp (FixedCenter.Large.twist u v J i j t σ)).re) := by
  refine ge_of_tendsto (tendsto_pinned e i (continuous_act _ _ _ _ _) (continuous_twist_re t)) ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
  rw [← act_pin]
  exact mean_twist_mono h3 h4 hij hJ hh
    (fun x => le_add_of_nonneg_right (mul_nonneg hs (pin_nonneg e x))) t

/-- Fixing spins decreases the transverse two-point function. -/
theorem pinned_le_kernel (h2 : 2 ≤ N.val) (h4 : N.val ≤ 4) (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e)
    (hh : ∀ x, 0 ≤ h x) (e : K ⊕ P ≃ I) (x y : I) :
    pinnedMean e i (act i u v J h) (fun σ => (σ x).val j * (σ y).val j) ≤
      kernel i j u v J h x y := by
  refine le_of_tendsto (tendsto_pinned e i (continuous_act _ _ _ _ _)
    ((ExternalField.Decay.continuous_coord x j).mul
      (ExternalField.Decay.continuous_coord y j))) ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
  rw [← act_pin]
  exact kernel_anti h2 h4 hij hJ hh
    (fun x => le_add_of_nonneg_right (mul_nonneg hs (pin_nonneg e x))) x y

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab
end
