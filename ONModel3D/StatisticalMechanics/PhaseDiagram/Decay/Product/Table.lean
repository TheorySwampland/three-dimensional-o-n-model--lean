module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Shear
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Slope
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Preserve
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Source

/-! Tables of windowed labels on a finite ferromagnetic graph,
large-charge/labelexchange.md. They are nonnegative, vanish unless the two
signs are equally numerous, and are read from the causal null directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product

open MeasureTheory
open StatisticalMechanics.LeeYang (mean prior beam causal signal causal_beam Admits admits_field
  linearField signal_add signal_smul signal_beam phase)
open LayerBridge.Capacity (exchange continuous_exchange)
open QuantumFieldTheory.SpinField.Critical.Charge (coord continuous_coord)
open QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation (tags)
open FixedCenter.Large.Charge
open scoped ComplexConjugate InnerProductSpace

variable {I E : Type*} [Fintype I] [Fintype E] {N : ℕ+} {i j : Fin N}
  {u v : E → I} {J : E → ℝ} {P M : Multiset (I → ℝ)}

/-- The label `∑ x, f x * z x` of a window. -/
def value (i j : Fin N) (f : I → ℝ) (σ : I → Spin N) : ℂ := ∑ x, (f x : ℂ) * coord i j (σ x)

/-- The product of positive labels `P` and negative labels `M`. -/
def labels (i j : Fin N) (P M : Multiset (I → ℝ)) (σ : I → Spin N) : ℂ :=
  (P.map fun f => value i j f σ).prod * (M.map fun f => conj (value i j f σ)).prod

/-- The mean of a table of labels. -/
def table (u v : E → I) (J : E → ℝ) (i j : Fin N) (P M : Multiset (I → ℝ)) : ℝ :=
  mean (exchange u v J) (fun σ => (labels i j P M σ).re)

omit [Fintype E] in
theorem continuous_value (i j : Fin N) (f : I → ℝ) : Continuous (value i j f) :=
  continuous_finsetSum _ fun x _ => continuous_const.mul
    ((continuous_coord i j).comp (continuous_apply x))

theorem continuous_multiset {X A : Type*} [TopologicalSpace X] (S : Multiset A) {F : A → X → ℂ}
    (h : ∀ a, Continuous (F a)) : Continuous fun x => (S.map fun a => F a x).prod := by
  induction S using Multiset.induction_on with
  | empty => simpa using continuous_const
  | cons a S ih =>
    have hc : Continuous fun x => F a x * (S.map fun a => F a x).prod := (h a).mul ih
    simpa only [Multiset.map_cons, Multiset.prod_cons] using hc

theorem continuous_labels (i j : Fin N) (P M : Multiset (I → ℝ)) :
    Continuous (labels i j P M) :=
  (continuous_multiset P fun f => continuous_value i j f).mul
    (continuous_multiset M fun f => Complex.continuous_conj.comp (continuous_value i j f))

theorem table_symm (u v : E → I) (J : E → ℝ) (i j : Fin N) (P M : Multiset (I → ℝ)) :
    table u v J i j P M = table u v J i j M P := by
  refine congrArg (mean _) (funext fun σ => ?_)
  rw [← Complex.conj_re (labels i j M P σ), labels, labels, map_mul, map_multiset_prod,
    map_multiset_prod, Multiset.map_map, Multiset.map_map, mul_comm]
  simp only [Function.comp_def, Complex.conj_conj]

omit [Fintype I] in
theorem generator_coord (hij : i ≠ j) (x : I) (σ : I → Spin N) :
    (plane hij).generator (x, i) σ = coord i j (σ x) := by
  have h := (plane hij).coordinate_neg (c := i) (by simp [plane]) (σ x).val
  rw [show (plane hij).swap i = j by simp [plane]] at h
  exact h

/-- A continuous label. -/
def valueMap (i j : Fin N) (f : I → ℝ) : C(I → Spin N, ℂ) := ⟨_, continuous_value i j f⟩

theorem value_mem (hij : i ≠ j) {f : I → ℝ} (hf : 0 ≤ f) :
    valueMap i j f ∈ cone (plane hij).generator := by
  have he : valueMap i j f = ∑ x, (f x : ℂ) • (plane hij).generator (x, i) := by
    ext σ
    rw [ContinuousMap.sum_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ContinuousMap.smul_apply, generator_coord, smul_eq_mul]
  rw [he]
  exact (cone _).sum_mem fun x _ => smul_mem_cone (mem_cone _ _) (hf x)

/-- The product of labels as a continuous function. -/
def labelMap (i j : Fin N) (P M : Multiset (I → ℝ)) : C(I → Spin N, ℂ) :=
  ⟨_, continuous_labels i j P M⟩

theorem label_mem (hij : i ≠ j) (hP : ∀ f ∈ P, 0 ≤ f) (hM : ∀ f ∈ M, 0 ≤ f) :
    labelMap i j P M ∈ cone (plane hij).generator := by
  have he : labelMap i j P M =
      (P.map (valueMap i j)).prod * (M.map fun f => star (valueMap i j f)).prod := by
    ext σ
    have h (S : Multiset (I → ℝ)) (F : (I → ℝ) → C(I → Spin N, ℂ)) :
        (S.map F).prod σ = (S.map fun f => F f σ).prod := by
      induction S using Multiset.induction_on with
      | empty => rfl
      | cons a S ih => simp only [Multiset.map_cons, Multiset.prod_cons, ContinuousMap.mul_apply, ih]
    rw [ContinuousMap.mul_apply, h, h]
    rfl
  rw [he]
  refine (cone _).mul_mem (multiset_prod_mem _ fun g hg => ?_)
    (multiset_prod_mem _ fun g hg => ?_)
  · obtain ⟨f, hf, rfl⟩ := Multiset.mem_map.mp hg
    exact value_mem hij (hP f hf)
  · obtain ⟨f, hf, rfl⟩ := Multiset.mem_map.mp hg
    exact (plane hij).star_mem (value_mem hij (hM f hf))

/-- The interaction as a continuous complex function. -/
def bondMap (N : ℕ+) (u v : E → I) (J : E → ℝ) : C(I → Spin N, ℂ) :=
  ⟨fun σ => (exchange u v J σ : ℂ),
    Complex.continuous_ofReal.comp (continuous_exchange (u := u) (v := v) (J := J) N)⟩

omit [Fintype I] in
theorem bond_mem (p : Pairing N) (u v : E → I) (hJ : ∀ e, 0 ≤ J e) :
    bondMap N u v J ∈ cone (p.generator (B := I)) := by
  have he : bondMap N u v J = ∑ e, (J e : ℂ) • ∑ c, (p.weight 0 c : ℂ) •
      (p.generator (B := I) (u e, p.swap c) * p.generator (v e, c)) := by
    ext σ
    change ((∑ e, J e * ⟪(σ (u e)).val, (σ (v e)).val⟫_ℝ : ℝ) : ℂ) = _
    rw [Complex.ofReal_sum, ContinuousMap.sum_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [ContinuousMap.smul_apply, ContinuousMap.sum_apply, Complex.ofReal_mul,
      ← p.turn.link_zero, ← Complex.ofReal_zero, p.link_eq_sum]
    rfl
  rw [he]
  exact (cone _).sum_mem fun e _ => smul_mem_cone ((cone _).sum_mem fun c _ =>
    smul_mem_cone ((cone _).mul_mem (mem_cone _ _) (mem_cone _ _)) (p.weight_nonneg _ _)) (hJ e)

theorem exp_apply (f : C(I → Spin N, ℂ)) (σ : I → Spin N) :
    NormedSpace.exp f σ = Complex.exp (f σ) := by
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) f).mapL (ContinuousMap.evalCLM ℂ σ)
  have h' := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (f σ)
  rw [← Complex.exp_eq_exp_ℂ] at h'
  exact h.unique h'

/-- A table with nonnegative windows is nonnegative. -/
theorem table_nonneg (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hP : ∀ f ∈ P, 0 ≤ f)
    (hM : ∀ f ∈ M, 0 ≤ f) : 0 ≤ table u v J i j P M := by
  have hH := continuous_exchange (u := u) (v := v) (J := J) N
  refine div_nonneg ?_ (LeeYang.partition_pos hH).le
  have h := (plane hij).integral_mem_nonneg ((cone _).mul_mem (label_mem hij hP hM)
    (exp_mem_cone (bond_mem (plane hij) u v hJ)))
  have hc : Continuous fun σ => (labelMap i j P M * NormedSpace.exp (bondMap N u v J)) σ :=
    ContinuousMap.continuous _
  have hi := integral_re (hc.integrable_of_hasCompactSupport (μ := prior I N) (.of_compactSpace _))
  simp only [RCLike.re_to_complex] at hi
  rw [← hi] at h
  refine h.trans_eq (integral_congr_ae (.of_forall fun σ => ?_))
  change ((labels i j P M σ) * NormedSpace.exp (bondMap N u v J) σ).re = _
  rw [exp_apply, show bondMap N u v J σ = ((exchange u v J σ : ℝ) : ℂ) from rfl,
    ← Complex.ofReal_exp, mul_comm, Complex.re_ofReal_mul, mul_comm]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product
end
