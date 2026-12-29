module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Hilbert
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Ring

/-! The finite conditional logarithms converge in the true Hilbert
space under the quantitative finite-volume separation estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Filter Reference Meet.Reading
open Meet.Taylor (loss table)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {κ C c : ℝ}

def inside_stage (q : Letters A) (m n : ℕ) : Hilbert q :=
  (Hilbert.tests q).expand (box n) fun x => Real.log (inside q (box n) (box m) x)

theorem inside_stage_difference (hκ : 0 < κ) (hq : Lower q κ) {m n N : ℕ}
    (hm : m ≤ n) (hn : n ≤ N) :
    ‖inside_stage q m N - inside_stage q m n‖ ^ 2 ≤
      loss κ (box m) ^ 2 * discrepancy q (Critical.Cut.box_subset hn) (box m) := by
  let h := Critical.Cut.box_subset hn
  let f (x : ↥(box N) → A) :=
    Real.log (inside q (box N) (box m) x) - Real.log (inside q (box n) (box m) (project h x))
  have he := (Hilbert.sample q (positive hq hκ)).norm_expand (box N) f
  change ‖(Hilbert.tests q).expand (box N) f‖ ^ 2 = ∑ x, entries q (box N) x * f x ^ 2 at he
  rw [inside_stage, inside_stage, (Hilbert.tests q).expand_refine h, Tests.expand_sub]
  change ‖(Hilbert.tests q).expand (box N) f‖ ^ 2 ≤ _
  rw [he]
  have hd := density_moment hκ hq h (Critical.Cut.box_subset hm) (k := 2) (by decide)
  change (∑ x, entries q (box N) x * |f x| ^ 2) ≤ _ at hd
  simpa only [sq_abs] using hd

theorem inside_limit (hκ : 0 < κ) (hq : Lower q κ) (m : ℕ) (_hC : 0 < C) (hc : 0 < c)
    (ha : ∀ {n N : ℕ}, m ≤ n → 4 ≤ n → ∀ hn : n ≤ N,
      discrepancy q (Critical.Cut.box_subset hn) (box m) ≤
        C * (1 + (n : ℝ)) ^ 2 * Real.exp (-(c * ((n : ℝ) - m)))) :
    ∃ F : Hilbert q, Tendsto (inside_stage q m) atTop (𝓝 F) ∧
      ∀ n, m ≤ n → 4 ≤ n →
        ‖F - inside_stage q m n‖ ^ 2 ≤
          loss κ (box m) ^ 2 * (C * (1 + (n : ℝ)) ^ 2 * Real.exp (-(c * ((n : ℝ) - m)))) := by
  let D (n : ℕ) :=
    loss κ (box m) ^ 2 * (C * (1 + (n : ℝ)) ^ 2 * Real.exp (-(c * ((n : ℝ) - m))))
  have hd : ∀ {n N : ℕ}, m ≤ n → 4 ≤ n → n ≤ N →
      ‖inside_stage q m N - inside_stage q m n‖ ^ 2 ≤ D n :=
    fun hm h₄ hn => (inside_stage_difference hκ hq hm hn).trans
      (mul_le_mul_of_nonneg_left (ha hm h₄ hn) (sq_nonneg _))
  have htop : Tendsto (fun n : ℕ => 1 + (n : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 tendsto_natCast_atTop_atTop
  have hD : Tendsto D atTop (𝓝 0) := by
    have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 c hc).comp htop).const_mul
      (loss κ (box m) ^ 2 * C * Real.exp (c * (1 + m)))
    rw [mul_zero] at ht
    refine ht.congr fun n => ?_
    simp only [Function.comp_apply, Real.rpow_two, D]
    rw [show -(c * ((n : ℝ) - m)) = c * (1 + m) + -c * (1 + n) by ring, Real.exp_add]
    ring
  let s := max m 4
  have hshift : Tendsto (fun n : ℕ => n + s) atTop atTop := tendsto_add_atTop_nat s
  have hseq : CauchySeq (fun n => inside_stage q m (n + s)) := by
    refine cauchySeq_of_le_tendsto_0' (fun n => Real.sqrt (D (n + s))) ?_ ?_
    · intro n N hn
      rw [dist_eq_norm, norm_sub_rev, ← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt (hd ((le_max_left m 4).trans (Nat.le_add_left s n))
        ((le_max_right m 4).trans (Nat.le_add_left s n)) (Nat.add_le_add_right hn s))
    · simpa only [Real.sqrt_zero, Function.comp_apply] using (hD.comp hshift).sqrt
  obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete hseq
  have hlim := (tendsto_add_atTop_iff_nat s).mp hF
  refine ⟨F, hlim, fun n hm h₄ => ?_⟩
  apply le_of_tendsto ((hlim.sub tendsto_const_nhds).norm.pow 2)
  filter_upwards [eventually_ge_atTop n] with N hn
  exact hd hm h₄ hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
