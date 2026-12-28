module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Collar

/-! Test each signed entry by nonnegative functions of that entry.
The negative part disappears first on the reference vector and
then on every vector in its cyclic span, without an absolute lower
bound on the reference density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical

open scoped InnerProductSpace Topology

namespace Collar

section One

variable {Ω E J : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {μ : Measure Ω} (c : Collar μ E J) (Y : Fiberwise μ E)

def mass (a : J × J) (v : Lp E 2 μ) :=
  ∫ z, (c.defect Y a z)^2 * ‖v z‖^2 ∂μ

theorem mass_nonneg (a : J × J) (v : Lp E 2 μ) : 0 ≤ c.mass Y a v :=
  integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

def test (a : J × J) (f : ℝ → ℝ) (v : Lp E 2 μ) :=
  ∫ z, f ((c.bin z).entry (Y.op z) a.1 a.2) * ((c.bin z).entry (Y.op z) a.1 a.2) *
    ‖v z‖^2 ∂μ

theorem mass_eq (a : J × J) (v : Lp E 2 μ) :
    c.mass Y a v = - c.test Y a (fun t => max (-t) 0) v := by
  rw [mass,test,← integral_neg]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only [defect]
  rcases le_total ((c.bin z).entry (Y.op z) a.1 a.2) 0 with h | h
  · rw [max_eq_left (neg_nonneg.mpr h)]
    ring
  · simp only [max_eq_right (neg_nonpos.mpr h),zero_pow (by decide : 2 ≠ 0),
      zero_mul,neg_zero]

theorem transfer (a : J × J) (v u w : Lp E 2 μ) {C : ℝ}
    (h : ∀ᵐ z ∂μ, ‖u z‖ ≤ C * ‖w z‖) :
    c.mass Y a v ≤ 2 * ‖v-u‖^2 + 2 * C^2 * c.mass Y a w := by
  have hf : ‖v-u‖ ^ 2 = ∫ z, ‖(v-u : Lp E 2 μ) z‖^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  rw [hf,mass,mass,← integral_const_mul,← integral_const_mul,← integral_add]
  · refine integral_mono_ae (c.defect_integrable Y v a)
      ((((Lp.memLp (v-u)).norm.integrable_sq).const_mul _).add
        ((c.defect_integrable Y w a).const_mul _)) ?_
    filter_upwards [h,Lp.coeFn_sub v u] with z hz he
    rw [he,Pi.sub_apply]
    have hv := (norm_le_insert' (v z) (u z)).trans
      ((add_comm _ _).trans_le (add_le_add le_rfl hz))
    have hs : ‖v z‖^2 ≤ 2 * ‖v z - u z‖ ^ 2 + 2 * (C * ‖w z‖) ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hv _).trans (by
        nlinarith only [sq_nonneg (‖v z - u z‖ - C * ‖w z‖)])
    refine (mul_le_mul_of_nonneg_left hs (sq_nonneg (c.defect Y a z))).trans ?_
    have hd : (c.defect Y a z)^2 ≤ 1 := pow_le_one₀ (le_max_right ..) (c.defect_le Y a z)
    rw [mul_add]
    exact add_le_add (mul_le_of_le_one_left (by positivity) hd) (le_of_eq (by ring))
  · exact (Lp.memLp (v-u)).norm.integrable_sq.const_mul _
  · exact (c.defect_integrable Y w a).const_mul _

end One

section Limit

variable {ι J : Type*} {l : Filter ι}
  {Ω E : ι → Type*} [∀ i, MeasurableSpace (Ω i)] [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] {μ : ∀ i, Measure (Ω i)}
  {c : ∀ i, Collar (μ i) (E i) J} {Y : ∀ i, Fiberwise (μ i) (E i)}
  {v w : ∀ i, Lp (E i) 2 (μ i)}

/-- Positivity of the physical pairing with every nonnegative
continuous multiplier of a signed entry. -/
def Tested (l : Filter ι) (c : ∀ i, Collar (μ i) (E i) J)
    (Y : ∀ i, Fiberwise (μ i) (E i)) (w : ∀ i, Lp (E i) 2 (μ i)) : Prop :=
  ∀ a : J × J, ∀ f : ℝ → ℝ, Continuous f → (∀ x, 0 ≤ f x) →
    ∃ r ≥ (0:ℝ), Tendsto (fun i => (c i).test (Y i) a f (w i)) l (𝓝 r)

def Cyclic (l : Filter ι) (w v : ∀ i, Lp (E i) 2 (μ i)) : Prop :=
  ∀ ε > (0:ℝ), ∃ C : ℝ, ∀ᶠ i in l, ∃ u : Lp (E i) 2 (μ i),
    ‖v i - u‖^2 ≤ ε ∧ ∀ᵐ z ∂μ i, ‖u z‖ ≤ C * ‖w i z‖

theorem Tested.mass_zero (h : Tested l c Y w) (a : J × J) :
    Tendsto (fun i => (c i).mass (Y i) a (w i)) l (𝓝 0) := by
  obtain ⟨r,hr,ht⟩ := h a (fun t => max (-t) 0)
    (continuous_id.neg.max continuous_const) (fun _ => le_max_right ..)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [ht.eventually_const_lt (by linarith : -ε < r)] with i hi
  rw [dist_zero_right,Real.norm_of_nonneg ((c i).mass_nonneg ..),(c i).mass_eq]
  exact neg_lt.mp hi

theorem Tested.member (h : Tested l c Y w) (hv : Cyclic l w v) (a : J × J) :
    Tendsto (fun i => (c i).mass (Y i) a (v i)) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨C,hC⟩ := hv (ε/4) (by positivity)
  have ht := (h.mass_zero a).const_mul (2 * C^2)
  rw [mul_zero] at ht
  filter_upwards [hC,ht.eventually_lt_const (half_pos hε)] with i hi hi'
  obtain ⟨u,hu,hw⟩ := hi
  rw [dist_zero_right,Real.norm_of_nonneg ((c i).mass_nonneg ..)]
  refine ((c i).transfer (Y i) a (v i) u (w i) hw).trans_lt ?_
  linarith only [hu,hi']

variable [Fintype J]

theorem Tested.cost_zero (h : Tested l c Y w) (hv : Cyclic l w v) :
    Tendsto (fun i => ∫ z, (c i).cost (Y i) (v i) z ∂μ i) l (𝓝 0) := by
  have ht := (tendsto_finsetSum Finset.univ fun a _ => h.member hv a).const_mul
    (4 * Fintype.card (J × J) : ℝ)
  rw [Finset.sum_const_zero,mul_zero] at ht
  exact ht.congr fun i => ((c i).cost_eq (Y i) (v i)).symm

end Limit
end Collar
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive
end
