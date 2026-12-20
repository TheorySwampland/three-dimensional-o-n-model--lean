module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Signs

/-! Finite-box lower bound in os/vector/activate.md (7).
Each translate in A has its own sign table. The exterior is fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped ENNReal NNReal Topology

variable {N : ℕ+} {i j : Fin N}

variable {k : ℕ} {s h : ℝ}

/-- Product of the activation factors over chosen translates. -/
def batch (A : Finset Site) (p : Fin k → Slot i j) (b : Site → Fin k → Bool)
    (s : ℝ) (σ : SpinConfiguration N) : ℝ :=
  ∏ a ∈ A, (1 + s * shifted a (window p (b a)) σ)

def tiltedBatch (Λ A : Finset Site) (e : Fin N) (p : Fin k → Slot i j)
    (b : Site → Fin k → Bool) (s h : ℝ) (σ : SpinConfiguration N) : ℝ :=
  batch A p b s σ * Real.exp (h * patchTotal e Λ σ)

theorem window_bounds (a : Site) (p : Fin k → Slot i j) (b : Fin k → Bool)
    (σ : SpinConfiguration N) :
    0 ≤ shifted a (window p b) σ ∧ shifted a (window p b) σ ≤ (3/2 : ℝ)^k := by
  have hx := productTest_bounds p b (pr i j (shift a σ))
  exact ⟨le_trans (by positivity) hx.1,hx.2⟩

variable (Λ A : Finset Site) (e : Fin N) (p : Fin k → Slot i j) (b : Site → Fin k → Bool)

theorem batch_nonneg (hs : 0 ≤ s) (σ : SpinConfiguration N) : 0 ≤ batch A p b s σ :=
  Finset.prod_nonneg fun a _ =>
    add_nonneg zero_le_one (mul_nonneg hs (window_bounds a p (b a) σ).1)

theorem continuous_batch (s : ℝ) : Continuous (batch A p b s) :=
  continuous_finsetProd _ fun a _ =>
    continuous_const.add ((shifted a (window p (b a))).continuous.const_mul _)

theorem continuous_tiltedBatch (s h : ℝ) : Continuous (tiltedBatch Λ A e p b s h) :=
  (continuous_batch _ _ _ _).mul ((continuous_patchTotal e Λ).const_mul _).rexp

theorem depends_tiltedBatch (s h : ℝ)
    (ha : ∀ a ∈ A, ∀ t : Fin k, a + (p t).1 ∈ Λ) :
    DependsOn (tiltedBatch Λ A e p b s h) (Λ : Set Site) := by
  intro σ τ he
  have hx : patchTotal e Λ σ = patchTotal e Λ τ :=
    Finset.sum_congr rfl fun x hx => by rw [he x hx]
  rw [tiltedBatch,tiltedBatch,hx]
  apply congrArg (· * _)
  apply Finset.prod_congr rfl
  intro a hm
  have hw : shifted a (window p (b a)) σ = shifted a (window p (b a)) τ := by
    change window _ _ (shift a σ) = window _ _ (shift a τ)
    rw [window_apply,window_apply]
    exact Finset.prod_congr rfl fun t _ => by simp only [shift,he _ (ha a hm t)]
  rw [hw]

theorem exp_linear_lower {x B : ℝ} (hx : 0 ≤ x) (hxB : x ≤ B) (hs : 0 ≤ s) :
    Real.exp (s*x - (s*B)^2) ≤ 1 + s*x := by
  have hu := mul_nonneg hs hx
  have hz : 0 < 1 + s*x := by linarith
  have ha : s*x - (s*x)^2 ≤ 1 - (1 + s*x)⁻¹ := by
    rw [le_sub_comm,inv_eq_one_div,div_le_iff₀ hz]
    nlinarith [pow_nonneg hu 3]
  have hsq := pow_le_pow_left₀ hu (mul_le_mul_of_nonneg_left hxB hs) 2
  exact (Real.exp_le_exp.mpr ((sub_le_sub_left hsq _).trans
    (ha.trans (Real.one_sub_inv_le_log_of_pos hz)))).trans_eq (Real.exp_log hz)

theorem lower_tiltedBatch (β : ℝ) (σ : SpinConfiguration N) (hs : 0 ≤ s) (h : ℝ) :
    Real.exp (s * (∑ a ∈ A, resample β Λ (shifted a (window p (b a))) σ) +
      h * resample β Λ (patch e Λ) σ - A.card * (s * (3/2 : ℝ)^k)^2) ≤
      ∫ τ, tiltedBatch Λ A e p b s h τ ∂(updateLaw β Λ σ).toMeasure := by
  let K := (s * (3/2 : ℝ)^k)^2
  let X := fun a τ => s * shifted a (window p (b a)) τ - K
  let Z := fun τ => (∑ a ∈ A, X a τ) + h * patch e Λ τ
  let μ := (updateLaw β Λ σ).toMeasure
  have hc (a : Site) : Continuous (X a) :=
    ((shifted a (window p (b a))).continuous.const_mul s).sub continuous_const
  have hi := continuous_finsetSum A fun a _ => hc a
  have hh := (patch e Λ).continuous.const_mul h
  have hz : Continuous Z := hi.add hh
  have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (μ := μ) (f := Z) (Filter.Eventually.of_forall fun _ => Set.mem_univ _)
    (hz.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hz.rexp.integrable_of_hasCompactSupport (.of_compactSpace _))
  have he : (∫ τ, Z τ ∂μ) =
      s * (∑ a ∈ A, resample β Λ (shifted a (window p (b a))) σ) +
      h * resample β Λ (patch e Λ) σ - A.card * K := by
    dsimp only [Z,μ]
    rw [integral_add (hi.integrable_of_hasCompactSupport (.of_compactSpace _))
      (hh.integrable_of_hasCompactSupport (.of_compactSpace _)),
      integral_finsetSum _ (fun a _ => (hc a).integrable_of_hasCompactSupport
        (.of_compactSpace _)),integral_const_mul,integral_updateLaw]
    have ha (a : Site) : (∫ τ, X a τ ∂(updateLaw β Λ σ).toMeasure) =
        s * resample β Λ (shifted a (window p (b a))) σ - K := by
      have hca := (shifted a (window p (b a))).continuous.const_mul s
      unfold X
      rw [integral_sub (hca.integrable_of_hasCompactSupport (.of_compactSpace _))
        (integrable_const _),
        integral_const_mul,integral_updateLaw,integral_const,probReal_univ,one_smul]
    simp only [ha,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
    ring
  rw [he] at hj
  refine hj.trans (integral_mono
    (hz.rexp.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((continuous_tiltedBatch _ _ _ _ _ _ _).integrable_of_hasCompactSupport
      (.of_compactSpace _)) ?_)
  intro τ
  change Real.exp (Z τ) ≤ tiltedBatch Λ A e p b s h τ
  unfold Z
  rw [Real.exp_add,Real.exp_sum]
  exact mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
    (fun a _ => exp_linear_lower (window_bounds a p (b a) τ).1
      (window_bounds a p (b a) τ).2 hs)) (Real.exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
end
