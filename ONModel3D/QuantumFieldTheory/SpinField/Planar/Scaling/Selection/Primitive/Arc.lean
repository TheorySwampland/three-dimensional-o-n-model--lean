module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Arc.Constant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Arc.Realization

/-! First relative order of the analytic replacement of a formal force.
The analytic generators need generate the integral closure only in the
formal ring. The force itself is not assumed convergent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

open IsLocalRing MvPowerSeries Module UniqueCFT.Rigidity UniqueCFT.Rigidity.Arc
open scoped Topology

variable {ι κ : Type} [Fintype ι] {F : ι → MvPowerSeries ι ℂ}

/-- For a power series ring every finite jet lifts before imposing
the equations, giving the converse to the finite jet criterion. -/
theorem dependent_iff_jets {x : MvPowerSeries ι ℂ} :
    Dependent F x ↔ ∀ n, ∀ φ : MvPowerSeries ι ℂ →ₐ[ℂ] Jet ℂ n, IsLocalHom φ →
      (∀ i, φ (F i) = 0) → φ x = 0 := by
  have : IsDomain (MvPowerSeries ι ℂ) := NoZeroDivisors.to_isDomain _
  refine ⟨?_,dependent_of_jets (residual_series ι)⟩
  intro hx n φ hl hφ
  exact jet_zero_of_replacement (f := F) (h := fun _ : Unit => x) (fun _ => hx)
    (fun _ => by rw [sub_self]; exact zero_mem _) φ hl hφ x
    (Ideal.subset_span (Set.mem_range_self ()))

variable [DecidableEq ι] [Fintype κ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (b : Basis ι ℝ E) {B : E →L[ℝ] E →L[ℝ] ℝ} {h : κ → (ι → ℝ) → ℝ}

/-- Construct a real analytic force with the same first jet and a constant
positive pairing. The error belongs to the maximal ideal times the
integral closure of the original force ideal. Both real norm estimates
hold at every point of the same neighborhood. -/
theorem FormalPairingTest.exists_replacement
    (ht : FormalPairingTest F (fun i j => (B (b j) (b i) : ℂ)))
    (hp : ∀ u : E, u ≠ 0 → 0 < B u u)
    (hreal : ∀ i d, (coeff d (F i)).im = 0)
    (hz : ∀ i, constantCoeff (F i) = 0)
    (hd : ∀ i j, constantCoeff (pderiv j (F i)) = 0)
    (hh : ∀ k, AnalyticAt ℝ (h k) 0)
    (hint : ∀ k, Dependent F (scalar (h k)))
    (hgen : ∀ x, Dependent F x → x ∈ Ideal.span (Set.range fun k => scalar (h k))) :
    ∃ f : E → E, AnalyticAt ℝ f 0 ∧ Relative (fun _ => B) f ∧
      (∀ i, F i - scalar (residual b f i) ∈
        maximalIdeal (MvPowerSeries ι ℂ) * Ideal.span (Set.range fun k => scalar (h k))) ∧
      (∃ V : ι → κ → MvPowerSeries ι ℂ, (∀ i k, Approx.Conv (V i k)) ∧
        ∀ i, scalar (residual b f i) = ∑ k, V i k * scalar (h k)) ∧
      ∃ K > (0:ℝ), ∀ᶠ x in 𝓝 (0:E),
        ‖fun k => h k (b.equivFunL x)‖ ≤ K * ‖f x‖ ∧
        ‖f x‖ ≤ K * ‖fun k => h k (b.equivFunL x)‖ := by
  obtain ⟨U,hF,hU⟩ := factor_of_real_force hreal hgen
  obtain ⟨W,hw,hc,hsk⟩ := ht.approximate (right_inverse_of_positive b hp) hh hF hU hint hgen
  obtain ⟨f,hf,hv⟩ := realize_force b hh hw
  obtain ⟨hz',hd'⟩ := flat_replacement b hz hd hint hF hf hv hc
  have hmod := replacement_error b hF hv hc
  have hrel := constant_relative_of_replacement b hf hz' hd' hp hint hmod hv hsk
  obtain ⟨K,hK,hl⟩ := generator_bound_of_replacement b hf hh hint hmod
  obtain ⟨D,_,hu⟩ := force_bound_of_factorization b hf hh hv
  refine ⟨f,hf,hrel,hmod,⟨_,fun i k => conv_realSeries (hw i k),hv⟩,
    max K D,hK.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hl,hu] with x hx hy
  exact ⟨hx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
    hy.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection
end
