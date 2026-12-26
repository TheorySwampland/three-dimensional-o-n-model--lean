module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram.Scale
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram.Interpolate

/-! Uniform exponential times factorial bound for the original table in compensating
directions. The lattice limit is taken at fixed auxiliary count and at fixed distinct
positions. The threshold in `Enough` is independent of the resulting lattice spacing. -/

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

variable {K B Z : ℝ} {d : ℕ}

/-- Geometric conditions on the original and additional magnetic labels. -/
structure Setting (i : Fin N) (f : Fin n → Fin N → ℝ) (p : Fin n → Space)
    (s A : Finset (Fin n)) (d : ℕ) (K Z : ℝ) : Prop where
  size : 1 ≤ s.card
  count : A.card = d
  disjoint : Disjoint s A
  unit : ∀ l, ∑ a ∈ univ.erase i, f l a ^ 2 = 1
  apart : Apart p
  cheap : ∀ k ∈ s, ∀ l ∈ s, edge i f p k l ≤ 1
  same : ∀ a ∈ A, ∀ b ∈ A, skew i (f a) (f b) = 0
  pos : 0 < Z
  range : ∀ z : ℝ, Z ≤ z → z ≤ 2 * Z → ∃ H : (Fin n ×ₗ Bool) → ℝ,
    Range (weights (edge i f p)) H (seats s s) (scale s.card) K ∧
    Cluster (weights (edge i f p)) H (seats s s) (seats A ∅) d z

theorem eval_bound (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hL : Low i j ν)
    (hP : Chain.Pinch i j ν) (hα : Chain.Positive i j ν)
    (hB : ∀ᶠ R in atTop, ‖Chain.coefficient i j ν R‖ ≤ B) (hk : B ^ 2 + 1 ≤ K / 4)
    (ht : Setting i f p s A d K Z) (hd : Enough s.card K d)
    {z : ℝ} (hz : Z ≤ z) (hz' : z ≤ 2 * Z) :
    ∀ᶠ R : ℕ in atTop,
      |(source i j ν R f (fun l => corner R (p l)) A s d).eval z| ≤
        cost K ^ s.card * (s.card : ℝ) ^ s.card := by
  obtain ⟨H, hH, hA⟩ := ht.range z hz hz'
  have h1 := wick_limit h hij hL hP hα ht.unit ht.apart ht.disjoint ht.cheap hB hk (z / d)
  have hK : 4 ≤ K := by nlinarith [sq_nonneg B]
  filter_upwards [h1, hB] with R hR hr
  have hg : |Chain.coefficient i j ν R / 2| ≤ K := by
    rw [abs_div, abs_two]
    rw [Real.norm_eq_abs] at hr
    nlinarith [sq_nonneg (B - 1)]
  have ha := hR.model ht.size hK hg hH hA ht.count hd
  have hp : 0 < term i j ν R f (fun l => corner R (p l)) A s (z / d) ∅ :=
    (by norm_num : (0 : ℝ) < 1 / 2).trans_le ha.leading_pos
  rw [source_eval]
  exact ha.top (optional_initial _ _) (optional_degree _ _) fun _ hz =>
    optional_stable h hij ht.unit _ _ ht.disjoint _ hp.ne' hz

def growth (K : ℝ) : ℝ := cost K * (4 * Real.exp 1) ^ 2

theorem growth_pos (hK : 1 ≤ K) : 0 < growth K :=
  mul_pos (cost_pos hK) (by positivity)

theorem high (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hL : Low i j ν)
    (hP : Chain.Pinch i j ν) (hα : Chain.Positive i j ν)
    (hB : ∀ᶠ R in atTop, ‖Chain.coefficient i j ν R‖ ≤ B) (hk : B ^ 2 + 1 ≤ K / 4)
    (ht : Setting i f p s A d K Z) (hd : Enough s.card K d) :
    ∀ᶠ R : ℕ in atTop,
      word i j ν R f (fun l => corner R (p l)) s s ≤ growth K ^ s.card * (s.card : ℝ) ^ s.card := by
  let m := 2 * s.card
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.mul_pos two_pos ht.size
  let r := Z / m
  have hr : 0 < r := div_pos ht.pos hm
  have he : m * r = Z := mul_div_cancel₀ _ hm.ne'
  have h1 : ∀ᶠ R : ℕ in atTop, ∀ l ∈ range (m + 1),
      |(source i j ν R f (fun a => corner R (p a)) A s d).eval (node m r l)| ≤
        cost K ^ s.card * (s.card : ℝ) ^ s.card := by
    refine (Finset.eventually_all _).mpr fun l hl => ?_
    have hx := node_mem hr hl
    rw [he] at hx
    exact eval_bound h hij hL hP hα hB hk ht hd hx.1 hx.2
  have hc := cost_pos (by nlinarith [sq_nonneg B] : 1 ≤ K)
  filter_upwards [h1] with R hR
  have h2 := interpolate_zero hr (by positivity : 0 ≤ cost K ^ s.card * (s.card : ℝ) ^ s.card)
    (source_degree h hij ht.same (fun l => corner R (p l)) R d s) hR
  rw [source_zero] at h2
  refine (le_abs_self _).trans (h2.trans_eq ?_)
  rw [growth, mul_pow (cost K), ← pow_mul]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram
end
