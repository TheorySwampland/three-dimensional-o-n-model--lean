module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination.Block
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The lattice spins under the action with pendants. Integration of the pendants leaves
one continuous positive weight at every site, so the domination applies, section 3 of
research/critical-state/work/moderate.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination

open MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (exchange)
open scoped InnerProductSpace

variable {N : ℕ+} (β : ℝ) (a b : Fin N) (k : ℕ) (s h : ℝ)

/-- The factor of one pendant. -/
def pendantFactor (u t : Spin N) : ℝ :=
  Real.exp (⟪u.val, t.val⟫_ℝ + h * t.val a + s * planar a b t)

theorem continuous_pendantFactor :
    Continuous (Function.uncurry (pendantFactor (N := N) a b s h)) := by
  have hc (c : Fin N) : Continuous fun p : Spin N × Spin N => p.2.val c :=
    (EuclideanSpace.proj c).continuous.comp (continuous_subtypeVal.comp continuous_snd)
  exact ((((continuous_subtypeVal.comp continuous_fst).inner
    (continuous_subtypeVal.comp continuous_snd)).add ((hc a).const_mul h)).add
      ((((hc a).pow 2).add ((hc b).pow 2)).const_mul s)).rexp

/-- The weight left at a lattice spin by its pendant. -/
def pendantWeight : C(Spin N, ℝ) where
  toFun u := ∫ t, pendantFactor a b s h u t ∂sphereLaw N
  continuous_toFun := by
    have h1 := continuous_parametric_integral_of_continuous (μ := sphereLaw N)
      (continuous_pendantFactor a b s h) (s := Set.univ) isCompact_univ
    simpa only [Measure.restrict_univ] using h1

theorem pendantWeight_pos (u : Spin N) : 0 < pendantWeight a b s h u := by
  have hc : Continuous (pendantFactor a b s h u) :=
    (continuous_pendantFactor a b s h).comp (Continuous.prodMk_right u)
  exact integral_exp_pos (hc.integrable_of_hasCompactSupport (.of_compactSpace _))

theorem exp_pendantAction (η ζ : DyadicTorus k → Spin N) :
    Real.exp (dyadicAction β a b k s h (Sum.elim η ζ)) =
      Real.exp (Large.action β (dyadicProjection k) η) *
        ∏ x, pendantFactor a b s h (η x) (ζ x) := by
  rw [← Large.Response.exchange_eq]
  simp only [pendantFactor, ← Real.exp_sum, ← Real.exp_add, dyadicAction, pendantAction,
    exchange, Fintype.sum_sum_type, source, sink, strength, Sum.elim_inl, Sum.elim_inr, one_mul,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  ring

/-- The integral of a function of the lattice spins. -/
theorem integral_lattice {G : (DyadicTorus k → Spin N) → ℝ} (hG : Continuous G) :
    ∫ σ, G (fun x => σ (.inl x)) * Real.exp (dyadicAction β a b k s h σ)
        ∂prior (Vertex (DyadicTorus k)) N =
      ∫ η, G η * (Real.exp (Large.action β (dyadicProjection k) η) *
        ∏ x, pendantWeight a b s h (η x)) ∂prior (DyadicTorus k) N := by
  have hp : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi fun _ : DyadicTorus k ⊕ DyadicTorus k => Spin N).symm
      ((prior (DyadicTorus k) N).prod (prior (DyadicTorus k) N))
      (prior (Vertex (DyadicTorus k)) N) :=
    measurePreserving_sumPiEquivProdPi_symm fun _ : DyadicTorus k ⊕ DyadicTorus k => sphereLaw N
  rw [← hp.integral_comp' fun σ => G (fun x => σ (.inl x)) *
    Real.exp (dyadicAction β a b k s h σ)]
  let F (z : (DyadicTorus k → Spin N) × (DyadicTorus k → Spin N)) : ℝ :=
    G z.1 * (Real.exp (Large.action β (dyadicProjection k) z.1) *
      ∏ x, pendantFactor a b s h (z.1 x) (z.2 x))
  have hx (x : DyadicTorus k) : Continuous
      fun z : (DyadicTorus k → Spin N) × (DyadicTorus k → Spin N) =>
        pendantFactor a b s h (z.1 x) (z.2 x) :=
    (continuous_pendantFactor a b s h).comp
      (f := fun z : (DyadicTorus k → Spin N) × (DyadicTorus k → Spin N) => (z.1 x, z.2 x))
      (((continuous_apply x).comp continuous_fst).prodMk
        ((continuous_apply x).comp continuous_snd))
  have hF : Continuous F := (hG.comp continuous_fst).mul
    (((Large.Response.continuous_action β (dyadicProjection k)).comp continuous_fst).rexp.mul
      (continuous_finsetProd _ fun x _ => hx x))
  have he (z : (DyadicTorus k → Spin N) × (DyadicTorus k → Spin N)) :
      G (fun x => (MeasurableEquiv.sumPiEquivProdPi
        fun _ : DyadicTorus k ⊕ DyadicTorus k => Spin N).symm z (.inl x)) *
          Real.exp (dyadicAction β a b k s h ((MeasurableEquiv.sumPiEquivProdPi
            fun _ : DyadicTorus k ⊕ DyadicTorus k => Spin N).symm z)) = F z := by
    have hz : (MeasurableEquiv.sumPiEquivProdPi
        fun _ : DyadicTorus k ⊕ DyadicTorus k => Spin N).symm z = Sum.elim z.1 z.2 := by
      funext x
      rcases x with x | x <;> rfl
    rw [hz, exp_pendantAction]
    rfl
  simp only [he]
  rw [integral_prod _ (hF.integrable_of_hasCompactSupport (.of_compactSpace _))]
  refine integral_congr_ae (.of_forall fun η => ?_)
  simp only [F]
  rw [integral_const_mul, integral_const_mul]
  congr 2
  exact integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun x t => pendantFactor a b s h (η x) t)

variable {β} {F : Spin N → ℝ} {C : ℝ}

/-- The exponential moment of the edge differences under the action with pendants. -/
theorem mean_exp_edge_le (hF : Continuous F) (hd : Dominated β F C)
    (g : DyadicTorus k × Fin 3 → ℝ) :
    mean (dyadicAction β a b k s h) (fun σ => Real.exp (∑ e, g e *
      (F (σ (.inl e.1)) - F (σ (.inl (Large.target (dyadicProjection k) e)))))) ≤
        Real.exp (C * ∑ e, g e ^ 2) := by
  have hx (x : DyadicTorus k) : Continuous fun η : DyadicTorus k → Spin N => F (η x) :=
    hF.comp (continuous_apply x)
  have hc : Continuous fun η : DyadicTorus k → Spin N => Real.exp (∑ e, g e *
      (F (η e.1) - F (η (Large.target (dyadicProjection k) e)))) :=
    (continuous_finsetSum _ fun e _ => continuous_const.mul
      ((hx _).sub (hx _))).rexp
  have h1 := integral_lattice β a b k s h hc
  have h2 := integral_lattice β a b k s h (G := fun _ => 1) continuous_const
  simp only [one_mul] at h2
  have h3 := hd k (pendantWeight a b s h) (pendantWeight_pos a b s h) g
  have h4 : 0 < ∫ η, Real.exp (Large.action β (dyadicProjection k) η) *
      ∏ x, pendantWeight a b s h (η x) ∂prior (DyadicTorus k) N := by
    have hw : Continuous fun η : DyadicTorus k → Spin N =>
        Real.exp (Large.action β (dyadicProjection k) η) * ∏ x, pendantWeight a b s h (η x) :=
      (Large.Response.continuous_action β (dyadicProjection k)).rexp.mul
        (continuous_finsetProd _ fun x _ =>
          (pendantWeight a b s h).continuous.comp (continuous_apply x))
    have hn (η : DyadicTorus k → Spin N) : 0 <
        Real.exp (Large.action β (dyadicProjection k) η) * ∏ x, pendantWeight a b s h (η x) :=
      mul_pos (Real.exp_pos _) (Finset.prod_pos fun x _ => pendantWeight_pos a b s h _)
    have hi := hw.integrable_of_hasCompactSupport (μ := prior (DyadicTorus k) N)
      (.of_compactSpace _)
    have := integral_exp_pos (μ := prior (DyadicTorus k) N) (f := fun η => Real.log
      (Real.exp (Large.action β (dyadicProjection k) η) * ∏ x, pendantWeight a b s h (η x)))
      (by simpa only [Real.exp_log (hn _)] using hi)
    simpa only [Real.exp_log (hn _)] using this
  rw [mean, partition, h1, h2, div_le_iff₀ h4]
  exact h3

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination
end
