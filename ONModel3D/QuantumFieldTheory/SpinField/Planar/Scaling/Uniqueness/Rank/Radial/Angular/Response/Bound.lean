module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Cutoff
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Schwarz
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Linarith

/-! Compact dual tests identify the square-integrable representative
inside the open chart. The cutoff is paid once on each linear test,
which controls its own square before taking a lower limit. -/
@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response


open MeasureTheory Filter
open scoped Topology


variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → X → ℝ} {f v : X → ℝ} {M : ℝ}

private theorem test_cost
    (hF : ∀ᶠ i in l, MemLp (F i) 2 μ ∧ cost μ (F i) ≤ M)
    (hv : MemLp v 2 μ) (ht : Tested l μ F f v) (hle : ∀ x, v x ^ 2 ≤ f x * v x) :
    cost μ v ≤ M := by
  have hu := integral_mono hv.integrable_sq ht.integrable hle
  have hb : |∫ x, f x * v x ∂μ|^2 ≤ M * cost μ v := by
    refine le_of_tendsto (ht.limit.abs.pow 2) ?_
    filter_upwards [hF] with i hi
    exact (schwarz_integral hi.1 hv).trans
      (mul_le_mul_of_nonneg_right hi.2 (cost_nonneg _ _))
  have hs : cost μ v ^ 2 ≤ M * cost μ v :=
    (pow_le_pow_left₀ (cost_nonneg _ _) (hu.trans (le_abs_self _)) 2).trans hb
  obtain ⟨i,_,hi⟩ := hF.exists
  have hM := (cost_nonneg μ (F i)).trans hi
  rcases (cost_nonneg μ v).eq_or_lt with hz|hz
  · exact hz.ge.trans hM
  rw [sq] at hs
  exact le_of_mul_le_mul_right hs hz

private theorem square_limit {w : ℕ → X → ℝ} (h : ∀ n, MemLp (w n) 2 μ)
    (hb : ∀ n, cost μ (w n) ≤ M) (ht : ∀ x, Tendsto (fun n => w n x) atTop (𝓝 (v x))) :
    MemLp v 2 μ := by
  have hm n := (h n).aestronglyMeasurable
  have ha := aestronglyMeasurable_of_tendsto_ae atTop hm (Filter.Eventually.of_forall ht)
  refine (memLp_two_iff_integrable_sq ha).mpr ⟨(ha.pow 2),?_⟩
  have hsq (n : ℕ) : (∫⁻ x, ‖w n x ^ 2‖ₑ ∂μ) ≤ ENNReal.ofReal M := by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (h n).integrable_sq]
    apply ENNReal.ofReal_le_ofReal
    have he (x : X) : ‖w n x ^ 2‖ = w n x ^ 2 := Real.norm_of_nonneg (sq_nonneg _)
    simp only [he]
    exact hb n
  have hu : ∀ x, ‖v x ^ 2‖ₑ = liminf (fun n => ‖w n x ^ 2‖ₑ) atTop :=
    fun x => ((ht x).pow 2).eNorm.liminf_eq.symm
  change (∫⁻ x, ‖v x ^ 2‖ₑ ∂μ) < ⊤
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := M))
  simp_rw [hu]
  exact (lintegral_liminf_le' (f := fun n x => ‖w n x ^ 2‖ₑ) (fun n => ((h n).integrable_sq.aestronglyMeasurable.aemeasurable.eNorm))).trans
    (le_trans liminf_le_limsup (limsup_le_of_le (by isBoundedDefault) (.of_forall hsq)))

theorem bound [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [BorelSpace X] [IsFiniteMeasure μ] {U : Set X}
    (hU : IsOpen U) (hF : ∀ᶠ i in l, MemLp (F i) 2 μ ∧ cost μ (F i) ≤ M)
    (hf : ContinuousOn f U)
    (ht : ∀ v : X → ℝ, Continuous v → HasCompactSupport v → tsupport v ⊆ U → Tested l μ F f v) :
    MemLp (U.indicator f) 2 μ := by
  obtain ⟨u,hc,hs,hb,hu⟩ := cutoff hU
  let w (n : ℕ) (x : X) := u n x * f x
  have hw (n) : tsupport (w n) ⊆ tsupport ⇑(u n) := tsupport_mul_subset_left
  have ha (n) : Continuous (w n) :=
    ((u n).continuous.continuousOn.mul hf).continuous_of_tsupport_subset hU
      ((hw n).trans (hs n))
  have hk (n) : HasCompactSupport (w n) := (hc n).of_isClosed_subset (isClosed_tsupport _) (hw n)
  have hm (n) : MemLp (w n) 2 μ := local_square (hk n) (ha n) (Set.Subset.rfl)
  refine square_limit (M := M) hm ?_ ?_
  · intro n
    refine test_cost hF (hm n) (ht _ (ha n) (hk n) ((hw n).trans (hs n))) ?_
    intro x
    have hd := mul_le_of_le_one_right (hb n x).1 (hb n x).2
    unfold w
    linarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg (f x))]
  intro x
  unfold w
  apply tendsto_const_nhds.congr'
  by_cases hx : x ∈ U
  · filter_upwards [hu x hx] with n hn
    rw [Set.indicator_of_mem hx,hn,one_mul]
  refine .of_forall fun n => ?_
  have hm' : u n x = 0 := by
    by_contra h'
    exact hx (hs n (subset_tsupport _ h'))
  simp only [Set.indicator_of_notMem hx,hm',zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response
end
