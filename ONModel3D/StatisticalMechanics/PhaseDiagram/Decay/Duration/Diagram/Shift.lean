module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram.Causal

/-! The shifted product in nullcone/diagram.md (3), before choosing the scale factors.
The auxiliary coefficient has a small positive real part. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram

open Filter MeasureTheory Finset Selector.Circle
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open QuantumFieldTheory.SpinField.NonGaussian.Pairing (pairSum pairSum_empty)
open Tensor (corner)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {n : ℕ} {f : Fin n → Fin N → ℝ} {p : Fin n → Space} {s A D : Finset (Fin n)}

variable {c w r : ℝ} {t : ℂ}

/-- A shift `r` on the mandatory labels and on the coefficient at the auxiliary sites. -/
def shifted (i : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (f : Fin n → Fin N → ℝ) (x : Fin n → Site) (A s : Finset (Fin n))
    (c w r : ℝ) (t : ℂ) : ℂ :=
  ∫ σ, (∏ k ∈ s, ((r : ℂ) + look (null i (f k)) (x k) σ)) *
    (∏ k ∈ s, (1 + (-Complex.I * t * c) * look (null i (f k)) (x k) σ)) *
    (∏ k ∈ A, (1 + ((r : ℂ) - Complex.I * w) * look (null i (f k)) (x k) σ)) ∂ν.toMeasure

theorem shifted_ne_zero (h : Threshold.BoundaryState β ν)
    (hf : ∀ l, ∑ a ∈ univ.erase i, f l a ^ 2 = 1)
    (x : Fin n → Site) (A s : Finset (Fin n)) (hc : 0 < c) (w : ℝ) (hr : 0 < r)
    (ht : 0 < t.im) : shifted i ν f x A s c w r t ≠ 0 := by
  let block (S : Finset (Fin n)) (q : ℂ) : List (Tag N) := S.toList.map fun a => (x a, f a, q)
  let q : ℂ := -Complex.I * t * c
  let y : ℂ := (r : ℂ) - Complex.I * w
  let l := block s (r⁻¹ : ℝ) ++ block s q ++ block A y
  have ha {S : Finset (Fin n)} {z : ℂ} (hz : 0 < z.re) (p) (hp : p ∈ block S z) :
      Allowed i p := by
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨hz, (hf k).le⟩
  have hl (p) (hp : p ∈ l) : Allowed i p := by
    rcases List.mem_append.mp hp with h1 | h1
    · rcases List.mem_append.mp h1 with h2 | h2
      · exact ha (by rw [Complex.ofReal_re]; exact inv_pos.mpr hr) _ h2
      · exact ha (by simp [q, mul_pos ht hc]) _ h2
    · exact ha (by simpa [y] using hr) _ h1
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have he : shifted i ν f x A s c w r t = (r : ℂ) ^ s.card * ∫ σ, factors i l σ ∂ν.toMeasure := by
    rw [shifted, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [factors, l, List.map_append, List.prod_append, block, List.map_map,
      prod_map_toList, Function.comp_apply, factor]
    conv_rhs => rw [← mul_assoc, ← mul_assoc, ← prod_const, ← prod_mul_distrib]
    refine congrArg (· * _) (congrArg (· * _) (prod_congr rfl fun a _ => ?_))
    rw [mul_add, mul_one, Complex.ofReal_inv, mul_inv_cancel_left₀ hr']
  rw [he]
  exact mul_ne_zero (pow_ne_zero _ hr') (factors_ne_zero h hl)

theorem continuous_shifted (i : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (f : Fin n → Fin N → ℝ) (x : Fin n → Site) (A s : Finset (Fin n)) (c w : ℝ) :
    Continuous fun p : ℝ × ℂ => shifted i ν f x A s c w p.1 p.2 := by
  let g (p : ℝ × ℂ) (σ : SpinConfiguration N) :=
    (∏ k ∈ s, ((p.1 : ℂ) + look (null i (f k)) (x k) σ)) *
    (∏ k ∈ s, (1 + (-Complex.I * p.2 * c) * look (null i (f k)) (x k) σ)) *
    (∏ k ∈ A, (1 + ((p.1 : ℂ) - Complex.I * w) * look (null i (f k)) (x k) σ))
  have hg : Continuous fun p : (ℝ × ℂ) × SpinConfiguration N => g p.1 p.2 := by
    have hl (k : Fin n) : Continuous fun p : (ℝ × ℂ) × SpinConfiguration N =>
        look (null i (f k)) (x k) p.2 := (continuous_look _ _).comp continuous_snd
    unfold g
    fun_prop
  simpa only [Measure.restrict_univ, g, shifted] using!
    continuous_parametric_integral_of_continuous (μ := ν.toMeasure) (f := g) hg isCompact_univ

def shifted_read (i : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (f : Fin n → Fin N → ℝ) (x : Fin n → Site) (r : ℝ) (s D T : Finset (Fin n)) : ℂ :=
  ∫ σ, (∏ k ∈ s, ((r : ℂ) + look (null i (f k)) (x k) σ)) *
    (∏ k ∈ T, look (null i (f k)) (x k) σ) *
    (∏ k ∈ D, look (null i (f k)) (x k) σ) ∂ν.toMeasure

theorem shifted_read_zero (i : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (f : Fin n → Fin N → ℝ) (x : Fin n → Site) (D : Finset (Fin n)) {T : Finset (Fin n)}
    (hs : Disjoint s T) :
    shifted_read i ν f x 0 s D T = read ν (fun k => null i (f k)) x (s ∪ T) D := by
  simp only [shifted_read, Selector.Circle.read, prod_union hs, Complex.ofReal_zero, zero_add]

theorem shifted_expand (i : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (f : Fin n → Fin N → ℝ) (x : Fin n → Site) (A s : Finset (Fin n)) (c w r : ℝ) (t : ℂ) :
    shifted i ν f x A s c w r t = ∑ D ∈ s.powerset, ∑ T ∈ A.powerset,
      ((-Complex.I * t * c) ^ D.card * ((r : ℂ) - Complex.I * w) ^ T.card) *
        shifted_read i ν f x r s D T := by
  let g (k : Fin n) := look (null i (f k)) (x k) (I := Site)
  let F (D T : Finset (Fin n)) (σ : SpinConfiguration N) :=
    (∏ k ∈ s, ((r : ℂ) + g k σ)) * (∏ k ∈ T, g k σ) * ∏ k ∈ D, g k σ
  let a := -Complex.I * t * c
  let b := (r : ℂ) - Complex.I * w
  let Z (D T : Finset (Fin n)) := a ^ D.card * b ^ T.card
  have he (σ : SpinConfiguration N) :
      (∏ k ∈ s, ((r : ℂ) + g k σ)) * (∏ k ∈ s, (1 + a * g k σ)) *
      (∏ k ∈ A, (1 + b * g k σ)) =
        ∑ D ∈ s.powerset, ∑ T ∈ A.powerset, Z D T * F D T σ := by
    rw [prod_one_add, prod_one_add, mul_sum s.powerset, sum_mul]
    refine sum_congr rfl fun D _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun T _ => ?_
    rw [prod_mul_distrib, prod_const, prod_mul_distrib, prod_const]
    unfold Z F
    ring
  have hi (D T) : Integrable (fun σ => Z D T * F D T σ) ν.toMeasure := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (.of_compactSpace _)
    have hc (k) : Continuous (g k) := continuous_look _ _
    exact continuous_const.mul (((continuous_finsetProd s fun k _ =>
      continuous_const.add (hc k)).mul (continuous_finsetProd T fun k _ => hc k)).mul
        (continuous_finsetProd D fun k _ => hc k))
  change (∫ σ, (∏ k ∈ s, ((r : ℂ) + g k σ)) * (∏ k ∈ s, (1 + a * g k σ)) *
      (∏ k ∈ A, (1 + b * g k σ)) ∂ν.toMeasure) = _
  simp only [he]
  rw [integral_finsetSum _ fun D _ => integrable_finsetSum _ fun T _ => hi D T]
  refine sum_congr rfl fun D _ => ?_
  rw [integral_finsetSum _ fun T _ => hi D T]
  exact sum_congr rfl fun T _ => integral_const_mul _ _

theorem shifted_stable (h : Threshold.BoundaryState β ν)
    (hf : ∀ l, ∑ a ∈ univ.erase i, f l a ^ 2 = 1)
    (x : Fin n → Site) (A s : Finset (Fin n)) (hc : 0 < c) (w : ℝ)
    (h0 : shifted i ν f x A s c w 0 0 ≠ 0)
    (ht : 0 < t.im) : shifted i ν f x A s c w 0 t ≠ 0 := by
  let F (m : ℕ) (t : ℂ) := shifted i ν f x A s c w (1 / (m + 1 : ℝ)) t
  refine LeeYang.limit_ne_zero (F := F) (U := {t : ℂ | 0 < t.im})
    (isOpen_lt continuous_const Complex.continuous_im) (fun m => ?_) (fun ρ _ => ?_)
    (.of_forall fun m z hz => shifted_ne_zero h hf x A s hc w Nat.one_div_pos_of_nat hz)
    h0 ht
  · simp only [F, shifted_expand]
    refine Differentiable.fun_sum fun _ _ => Differentiable.fun_sum fun _ _ => ?_
    fun_prop
  · exact Graph.Source.uniform_zero (G := shifted i ν f x A s c w)
      (continuous_shifted i ν f x A s c w) tendsto_one_div_add_atTop_nhds_zero_nat ρ

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram
end
