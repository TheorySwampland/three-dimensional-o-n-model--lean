module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer.Batch
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Tile.Bound

/-! Compare with the dyadic product law on the injective interior,
then restore the full cyclic product for the layer trace estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped Topology InnerProductSpace

variable {N : ℕ+} {Q k d : ℕ} {β : ℝ} {ρ : ProbabilityMeasure (Pair N)}

private theorem integral_exp_le (μ : Measure (Pair N)) [IsFiniteMeasure μ]
    {f g : Pair N → ℝ} {a : ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, f x - g x ≤ a) :
    (∫ x, Real.exp (f x) ∂μ) ≤ Real.exp a * ∫ x, Real.exp (g x) ∂μ := by
  rw [← integral_const_mul]
  apply integral_mono (hf.rexp.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hg.rexp.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _)
  intro x
  change Real.exp (f x) ≤ Real.exp a * Real.exp (g x)
  rw [← Real.exp_add,Real.exp_le_exp]
  exact sub_le_iff_le_add.mp (h x)

theorem SurfaceBound.batch (hs : SurfaceBound β ρ) (ht : Stationary ρ) (hQ : 0 < Q)
    (H : C(DoublePatch N Q,ℝ)) :
    ∃ A : ℝ, ∀ k d : ℕ, Q+3 ≤ halfSide k → 2^(k+2) = d*Q →
      Real.exp ((2^(k+2):ℝ) * ((d*d:ℕ):ℝ) * ∫ p, H (layers Q 0 p) ∂ρ.toMeasure) ≤
        Real.exp (A * area k Q) *
          ∫ p, Real.exp (Layer.batch H (Finset.univ : Finset (Position k d)) p)
            ∂periodic N β k := by
  obtain ⟨C,hC⟩ := hs
  refine ⟨2*‖H‖ + |C|,?_⟩
  intro k d hk h
  have hi := continuous_batch H (interior k Q d)
  have hf := continuous_batch H (Finset.univ : Finset (Position k d))
  have he := batch_seam H hQ hk h
  have hl := integral_exp_le ρ.toMeasure hf hi fun x => (le_abs_self _).trans (he x)
  have hr := integral_exp_le (periodic N β k) hi hf fun x =>
    (le_abs_self _).trans ((abs_sub_comm _ _).le.trans (he x))
  have hs := hC (radius k) k (injective_chart (by omega)) _ hi.rexp
    (fun _ => (Real.exp_pos _).le)
    (fun p q he => congrArg Real.exp (local_batch H hk p q he))
  have hb : C * ((box (radius k+1) \ box (radius k)).card:ℝ) ≤ |C| * area k Q :=
    mul_le_mul (le_abs_self _) (boundary_le_area hk) (by positivity) (abs_nonneg _)
  refine (exp_integral_layers_le H ht k d).trans (hl.trans ?_)
  have hu := hs.trans (mul_le_mul (Real.exp_le_exp.mpr hb) hr
    (integral_nonneg fun _ => (Real.exp_pos _).le) (Real.exp_pos _).le)
  refine (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le).trans_eq ?_
  rw [← mul_assoc,← mul_assoc,← Real.exp_add,← Real.exp_add]
  congr 2
  ring

theorem SurfaceBound.blocks (hs : SurfaceBound β ρ) (ht : Stationary ρ) (hQ : 0 < Q)
    (W : Patch N Q → Patch N Q → ℝ) (hc : Continuous (Function.uncurry W))
    (hp : ∀ x y, 0 < W x y) :
    ∃ A : ℝ, ∀ k d : ℕ, Q+3 ≤ halfSide k → 2^(k+2) = d*Q →
      ∀ b : ℝ, BlockBound k d β W (Real.exp b) →
        (2^(k+2):ℝ) * ((d*d:ℕ):ℝ) *
          (∫ p, Real.log (W (read Q 0 p) (read Q step p)) ∂ρ.toMeasure) ≤
            A * area k Q + b := by
  let H : C(DoublePatch N Q,ℝ) := ⟨fun z => Real.log (W z.1 z.2),
    hc.log fun _ => (hp _ _).ne'⟩
  have hH (z : DoublePatch N Q) : H z = Real.log (W z.1 z.2) := rfl
  obtain ⟨A,hA⟩ := hs.batch ht hQ H
  refine ⟨A,?_⟩
  intro k d hk h b hb
  have hl := hA k d hk h
  have he (p : Pair N) :
      Real.exp (Layer.batch H (Finset.univ : Finset (Position k d)) p) =
      ∏ z, ∏ j, W (read Q (origin k Q d z j) p) (read Q (origin k Q d z j + step) p) := by
    rw [Layer.batch,Real.exp_sum,Fintype.prod_prod_type]
    simp only [hH,layers,anchor,Real.exp_log (hp _ _)]
  rw [← Real.exp_le_exp,Real.exp_add]
  simp only [he] at hl
  have hu := hl.trans (mul_le_mul_of_nonneg_left
    (Tile.integral_blocks_le h W hc _ hb) (Real.exp_pos _).le)
  simpa only [hH,layers,zero_add] using hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer
end
