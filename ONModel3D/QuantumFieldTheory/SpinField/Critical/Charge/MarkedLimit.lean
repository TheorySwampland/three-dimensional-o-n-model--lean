module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.MarkedMatrix
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.EasyPlane

/-! Pass to the true easy-plane weight with the two marked readings
held fixed. The same integrable majorant works for every approximation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi

open Filter MeasureTheory Matrix
open scoped Topology

variable {Ω κ : Type} [Fintype κ]

theorem marked_product_limit [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : κ → Ω → ℂ) (hf : ∀ k, Continuous (f k)) {g : Ω → ℂ} (hg : Continuous g) :
    Tendsto (fun n : ℕ => ∫ ω, g ω * ∏ k, (1 + f k ω / n)^n ∂μ) atTop
      (𝓝 (∫ ω, g ω * Complex.exp (∑ k, f k ω) ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence
    (fun ω => ‖g ω‖ * ∏ k, Real.exp ‖f k ω‖) ?_ ?_ ?_ ?_
  · intro n
    have hc : Continuous (fun ω => ∏ k, (1 + f k ω / n)^n) :=
      continuous_finsetProd _ fun k _ => (continuous_const.add ((hf k).div_const _)).pow n
    exact (hg.mul hc).aestronglyMeasurable
  · exact (hg.norm.mul (continuous_finsetProd _ fun k _ =>
      (hf k).norm.rexp)).integrable_of_hasCompactSupport (.of_compactSpace _)
  · intro n
    apply Eventually.of_forall
    intro ω
    rw [norm_mul,norm_prod]
    exact mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => norm_approximant _ _))
      (norm_nonneg _)
  · apply Eventually.of_forall
    intro ω
    rw [Complex.exp_sum]
    exact tendsto_const_nhds.mul (tendsto_finsetProd _ fun k _ =>
      Complex.tendsto_one_add_div_pow_exp (f k ω))

variable {V : Type} [Fintype V] (i j : V) (w : V → Profile)

namespace Term

variable (G : κ → Term V)

def replicated (n : ℕ) := approximant (fun k : κ × Fin n => G k.1) (n : ℝ)⁻¹

omit [Fintype V] in
theorem replicated_eq (n : ℕ) (ω : V → Rotor) :
    replicated G n ω = ∏ k, (1 + reading 0 ω (G k) / n) ^ n := by
  simp only [replicated,approximant,Fintype.prod_prod_type,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,Complex.ofReal_inv,Complex.ofReal_natCast,div_eq_mul_inv,mul_comm]

theorem openMatrix_exp (hg : ∀ k, (G k).Admissible) (hn : ∀ k, (G k).Neutral) :
    OnePositive (openMatrix i j w (fun ω => Complex.exp (∑ k, reading 0 ω (G k)))) ∧
      ∀ r t, 0 ≤ openMatrix i j w (fun ω => Complex.exp (∑ k, reading 0 ω (G k))) r t := by
  let M := fun n => openMatrix i j w (replicated G n)
  let A := openMatrix i j w (fun ω => Complex.exp (∑ k, reading 0 ω (G k)))
  have hm (r t) : Tendsto (fun n => M n r t) atTop (𝓝 (A r t)) := by
    simp only [M,A,openMatrix,Matrix.of_apply,replicated_eq]
    exact (Complex.continuous_re.tendsto _).comp <|
      marked_product_limit (productLaw w) (fun k ω => reading 0 ω (G k))
        (fun k => continuous_reading 0 _) (continuous_openReading r t i j)
  have hlim : Tendsto M atTop (𝓝 A) :=
    tendsto_pi_nhds.mpr fun r => tendsto_pi_nhds.mpr fun t => hm r t
  have hs : ∀ᶠ n : ℕ in atTop, ∀ k, (n : ℝ)⁻¹ * (G k).cap ≤ 1 := by
    apply eventually_all.mpr
    intro k
    have ht := (tendsto_const_nhds (x := (G k).cap)).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with n hn'
    rw [mul_comm,← div_eq_mul_inv]
    exact le_of_lt hn'
  have hM : ∀ᶠ n in atTop, OnePositive (M n) ∧ ∀ r t, 0 ≤ M n r t := by
    filter_upwards [hs] with n h
    exact openMatrix_regular i j w (fun k : κ × Fin n => G k.1)
      (fun k => hg k.1) (fun k => hn k.1) (s := (n : ℝ)⁻¹) (by positivity) (fun k => h k.1)
  exact ⟨onePositive_of_tendsto hlim (hM.mono fun _ h => h.1),
    fun r t => ge_of_tendsto (hm r t) (hM.mono fun _ h => h.2 r t)⟩

end Term

namespace EasyPlane

variable {E : Type} [Fintype E] (G : EasyPlane V E)

def neutral : E ⊕ V → Term V
  | .inl e => .edge (G.left e) (G.right e) (G.planar e) (G.axial e)
  | .inr v => .field v (G.field v)

theorem marked_regular :
    OnePositive (openMatrix i j w (fun ω => (G.weight ω : ℂ))) ∧
      ∀ r t, 0 ≤ openMatrix i j w (fun ω => (G.weight ω : ℂ)) r t := by
  have h := Term.openMatrix_exp i j w G.neutral
    (by rintro (e|v); exact G.easy e; trivial) (by rintro (e|v) <;> trivial)
  have he (ω : V → Rotor) :
      Complex.exp (∑ k, Term.reading 0 ω (G.neutral k)) = G.weight ω := by
    simp only [weight,energy,Complex.ofReal_exp,Complex.ofReal_add,Complex.ofReal_sum,
      Complex.ofReal_mul,Fintype.sum_sum_type,neutral,Term.reading]
  simp_rw [he] at h
  exact h

end EasyPlane

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi
end
