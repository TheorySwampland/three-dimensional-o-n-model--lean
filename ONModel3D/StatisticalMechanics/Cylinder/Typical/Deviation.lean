module

public import ONModel3D.StatisticalMechanics.Cylinder.Typical.Limit
import Mathlib.Tactic

/-! A uniform interval of linear-in-width tilts, and the two signed exponential inequalities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Typical

open MeasureTheory Finset
open scoped InnerProductSpace

open Filter PhaseDiagram
open scoped Topology
open FixedCenter.Large (prismMap)

variable {N : ℕ+} {β ε : ℝ} {r : ℕ} [NeZero r]

theorem interval (hN : 2 ≤ N.val) (hβ : 0 < β) (hr : 0 < r) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L in Shape.widths, ∀ a : ℝ, |a| < δ →
      |moment N β (prismMap (r*L.val) L.val) (a * L.val) -
        spontaneousMagnetization N β ^ 2| < ε := by
  let l := Shape.widths ×ˢ 𝓝 (0 : ℝ)
  have hL : Tendsto (fun i : ℕ+ × ℝ => i.1.val) l atTop := by
    have ht : Tendsto PNat.val Shape.widths atTop := by
      refine (tendsto_atTop.2 fun n => ?_).mono_left Shape.widths_le
      filter_upwards [eventually_ge_atTop (⟨n+1, by omega⟩ : ℕ+)] with L h
      exact Nat.le_trans (Nat.le_succ n) h
    exact ht.comp tendsto_fst
  have hs : Tendsto (fun i : ℕ+ × ℝ => |i.2 * i.1.val| / i.1.val) l (𝓝 0) := by
    have ha : Tendsto (fun i : ℕ+ × ℝ => |i.2|) l (𝓝 0) := by
      simpa only [abs_zero] using
        (tendsto_snd : Tendsto (fun i : ℕ+ × ℝ => i.2) l (𝓝 0)).abs
    refine ha.congr fun i => ?_
    have hi : 0 < (i.1.val : ℝ) := by exact_mod_cast i.1.pos
    rw [abs_mul, abs_of_pos hi, mul_div_cancel_right₀ _ hi.ne']
  have ht := moment_limit (L := Prod.fst) (s := fun i : ℕ+ × ℝ => i.2 * i.1.val)
    hN hβ hr hL (tendsto_fst.eventually Shape.even) hs
  obtain ⟨P,hP,Q,hQ,h⟩ := eventually_prod_iff.mp (Metric.tendsto_nhds.mp ht ε he)
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp (show {a | Q a} ∈ 𝓝 (0 : ℝ) from hQ)
  refine ⟨δ,hδ,hP.mono fun L hL a ha => ?_⟩
  rw [← Real.dist_eq]
  exact h hL (hb (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ha))

variable {X : Type} [AddCommGroup X] [Fintype X] {p : Site →+ X}

theorem event (s u : ℝ) {E : Set (PeriodicConfig N X)}
    (h : ∀ σ ∈ E, u + s * moment N β p s ≤ source s σ) :
    (torusLaw N β p).toMeasure.real E ≤ Real.exp (-u) := by
  let μ := (torusLaw N β p).toMeasure
  have hi := (continuous_source s).rexp.integrable_of_hasCompactSupport
    (μ := μ) (.of_compactSpace _)
  have hZ := (Real.log_le_iff_le_exp (integral_exp_pos hi)).mp (variational N β p s)
  apply le_of_mul_le_mul_left _ (Real.exp_pos (u + s * moment N β p s))
  rw [← Real.exp_add, show u + s * moment N β p s + -u = s * moment N β p s by ring]
  have hsub : E ⊆ {σ | Real.exp (u + s * moment N β p s) ≤ Real.exp (source s σ)} :=
    fun σ hσ => Real.exp_le_exp.mpr (h σ hσ)
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top μ _))
    (Real.exp_pos _).le).trans ((mul_meas_ge_le_integral_of_nonneg
      (.of_forall fun _ => (Real.exp_pos _).le) hi _).trans hZ)

theorem deviation {s m : ℝ} (hs : 0 ≤ s) (hm : 0 ≤ m) (he : 0 < ε)
    (hpos : |moment N β p s - m^2| < ε^2 / 2)
    (hneg : |moment N β p (-s) - m^2| < ε^2 / 2) :
    (torusLaw N β p).toMeasure.real {σ | ε ≤ |‖torusMean σ‖ - m|} ≤
      2 * Real.exp (-(s * (ε^2/2))) := by
  let U := {σ : PeriodicConfig N X | ε ≤ ‖torusMean σ‖ - m}
  let D := {σ : PeriodicConfig N X | ε ≤ -(‖torusMean σ‖ - m)}
  have hsub : {σ : PeriodicConfig N X | ε ≤ |‖torusMean σ‖ - m|} ⊆ U ∪ D :=
    fun σ hσ => le_abs.mp (show ε ≤ |‖torusMean σ‖ - m| from hσ)
  rw [two_mul]
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add (event s _ ?_) (event (-s) _ ?_)))
  · intro σ hσ
    change ε ≤ ‖torusMean σ‖ - m at hσ
    rw [source, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ hs
    have h1 := pow_le_pow_left₀ (add_nonneg he.le hm)
      (show ε + m ≤ ‖torusMean σ‖ by linarith) 2
    nlinarith [(abs_lt.mp hpos).2]
  · intro σ hσ
    change ε ≤ -(‖torusMean σ‖ - m) at hσ
    rw [source, neg_mul, neg_mul, ← mul_neg, ← mul_neg, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ hs
    have h1 := pow_le_pow_left₀ (add_nonneg he.le (norm_nonneg _))
      (show ε + ‖torusMean σ‖ ≤ m by linarith) 2
    nlinarith [(abs_lt.mp hneg).1, norm_nonneg (torusMean σ)]


end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Typical
end
