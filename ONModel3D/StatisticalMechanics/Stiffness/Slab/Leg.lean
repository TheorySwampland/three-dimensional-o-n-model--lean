module

public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Action
public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Analytic
public import ONModel3D.StatisticalMechanics.LeeYang.Partition
public import ONModel3D.StatisticalMechanics.FixedCenter.Pin

/-! A finite graph with field legs which are turned in one plane, each with its
own angular speed. The partition function extends to complex angles. It has
no zeros as long as the real angles of all legs stay below a quarter turn. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab

open MeasureTheory PhaseDiagram LeeYang
open LayerBridge.Capacity (exchange)
open FixedCenter (poleSpin poleSpin_apply)
open scoped InnerProductSpace

variable {I E K : Type} [Fintype I] [Fintype E] [Fintype K] {N : ℕ+} {i j : Fin N}
  {u v : E → I} {J : E → ℝ} {κ : K → I} {g d : K → ℝ}


/-- The exponent with every leg `k` turned by the angle `z * d k`. -/
def legAction (i j : Fin N) (u v : E → I) (J : E → ℝ) (κ : K → I) (g d : K → ℝ) (z : ℂ)
    (σ : I → Spin N) : ℂ :=
  (exchange u v J σ : ℂ) + ∑ k, (g k : ℂ) * (Complex.cos (z * d k) * ((σ (κ k)).val i : ℂ) -
    Complex.sin (z * d k) * ((σ (κ k)).val j : ℂ))

/-- The partition function at a complex angle. -/
def legValue (i j : Fin N) (u v : E → I) (J : E → ℝ) (κ : K → I) (g d : K → ℝ) (z : ℂ) : ℂ :=
  ∫ σ, Complex.exp (legAction i j u v J κ g d z σ) ∂prior I N

/-- The total strength of the legs at a site. -/
def legTotal [DecidableEq I] (κ : K → I) (g : K → ℝ) (x : I) : ℝ := ∑ k with κ k = x, g k

omit [Fintype E] in
theorem sum_leg [DecidableEq I] (f : K → I → ℂ) :
    ∑ k, f k (κ k) = ∑ x, ∑ k with κ k = x, f k x := by
  rw [← Finset.sum_fiberwise Finset.univ κ fun k => f k (κ k)]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k hk => ?_
  rw [(Finset.mem_filter.mp hk).2]

omit [Fintype I] in
theorem continuous_legAction (z : ℂ) :
    Continuous (legAction (N := N) i j u v J κ g d z) := by
  have hx (x : I) (c : Fin N) : Continuous fun σ : I → Spin N => (σ x).val c :=
    (EuclideanSpace.proj c).continuous.comp (continuous_subtypeVal.comp (continuous_apply x))
  have he : Continuous (exchange (N := N) u v J) :=
    continuous_finsetSum _ fun e _ => continuous_const.mul
      ((continuous_subtypeVal.comp (continuous_apply (u e))).inner (𝕜 := ℝ)
        (continuous_subtypeVal.comp (continuous_apply (v e))))
  exact (Complex.continuous_ofReal.comp he).add (continuous_finsetSum _ fun k _ =>
    continuous_const.mul ((continuous_const.mul (Complex.continuous_ofReal.comp (hx _ i))).sub
      (continuous_const.mul (Complex.continuous_ofReal.comp (hx _ j)))))

theorem legAction_zero [DecidableEq I] (σ : I → Spin N) :
    legAction i j u v J κ g d 0 σ = (act i u v J (legTotal κ g) σ : ℂ) := by
  simp only [legAction, zero_mul, Complex.cos_zero, Complex.sin_zero, one_mul, sub_zero, act,
    projection, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul]
  refine congrArg (_ + ·) ((sum_leg fun k x => (g k : ℂ) * ((σ x).val i : ℂ)).trans ?_)
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [legTotal, Complex.ofReal_sum, Finset.sum_mul]

theorem legValue_zero [DecidableEq I] :
    legValue (N := N) i j u v J κ g d 0 = (partition (act i u v J (legTotal κ g)) : ℂ) := by
  rw [legValue, partition, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [legAction_zero, Complex.ofReal_exp]

/-- The axis `j` as a transverse direction of the axis `i`. -/
def side (hij : i ≠ j) : transverse (poleSpin i) :=
  ⟨EuclideanSpace.single j 1, by
    refine Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ?_
    change ⟪EuclideanSpace.single i (1:ℝ), EuclideanSpace.single j (1:ℝ)⟫_ℝ = 0
    rw [EuclideanSpace.inner_single_left]
    simp [hij]⟩

theorem inner_side (hij : i ≠ j) (s : Spin N) :
    ⟪side hij, (transverse (poleSpin i)).orthogonalProjectionOnto s.val⟫_ℝ = s.val j := by
  rw [Submodule.coe_inner, side]
  have h := (transverse (poleSpin i)).inner_orthogonalProjectionOnto_eq_of_mem_right
    (side hij) s.val
  rw [Submodule.coe_inner, real_inner_comm] at h
  refine h.trans ?_
  change ⟪s.val, EuclideanSpace.single j (1:ℝ)⟫_ℝ = _
  rw [EuclideanSpace.inner_single_right]
  simp

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab
end
