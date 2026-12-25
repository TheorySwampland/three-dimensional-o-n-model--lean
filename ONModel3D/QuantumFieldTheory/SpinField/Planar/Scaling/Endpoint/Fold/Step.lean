module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold.Step.Barrier

/-! The positive folded expansion of sector/fold.md (2)–(5), read by
removing one cosine label at a time. The induction runs simultaneously
over all center charges and all vectors of residual radii. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold

open Filter StatisticalMechanics.PhaseDiagram XY NonGaussian.Bridge
open scoped Topology

variable {I E : Type} [Fintype I] [Fintype E] (g : Graph I E) {c : ℝ} {P : Pay I}

private theorem cons_nonneg [DecidableEq I] (l : List I)
    (hs : ∀ r : I → ℝ, 0 ≤ r → r ≤ 1 →
      ∀ (p : XY.Charge I) (a : I), 0 ≤ read g c P r p (l.erase a))
    (r : I → ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (p : XY.Charge I) (a : I) :
    0 ≤ read g c P r p (a::l) := by
  obtain ⟨M,hM,h⟩ := Step.read_bound g c P
  have bound (n : ℕ) : ∀ u : I → ℝ, 0 ≤ u → u ≤ 1 →
      ∀ (q : XY.Charge I) (i : I),
        -(M * (1/2 : ℝ)^n * Step.weight g u) ≤ read g c P u q (i::l) := by
    induction n with
    | zero =>
      intro u hu hu' q i
      rw [pow_zero,mul_one]
      exact (neg_le_neg (le_mul_of_one_le_right hM (Step.weight_one g hu))).trans
        (h _ hu hu' _ _)
    | succ n ih =>
      intro u hu hu' q i
      rw [pow_succ,← mul_assoc, mul_one_div]
      exact Step.improve g l hs (by positivity) ih u hu hu' q i
  have ht := (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul M).mul_const (Step.weight g r)).neg
  rw [mul_zero,zero_mul,neg_zero] at ht
  exact le_of_tendsto' ht fun n => bound n r h0 h1 p a

/-- Empty words suffice. Each derivative either removes two labels or moves
one along an edge. The exponential bound controls arbitrarily many moves. -/
theorem read_nonneg (hb : ∀ r : I → ℝ, 0 ≤ r → r ≤ 1 → ∀ p, 0 ≤ read g c P r p [])
    {r : I → ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (p : XY.Charge I) (l : List I) :
    0 ≤ read g c P r p l := by
  classical
  suffices h : ∀ n : ℕ, ∀ m : List I, m.length ≤ n → ∀ u : I → ℝ,
      0 ≤ u → u ≤ 1 → ∀ q, 0 ≤ read g c P u q m from h _ l le_rfl r h0 h1 p
  intro n
  induction n with
  | zero =>
    intro m hm
    rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hm)]
    exact hb
  | succ n ih =>
    rintro (_|⟨a,m⟩) hm
    · exact hb
    · intro u hu hu' q
      refine cons_nonneg g m (fun v hv hv' b i => ?_) u hu hu' q a
      exact ih _ (List.length_erase_le.trans (Nat.le_of_succ_le_succ hm)) v hv hv' b

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold
