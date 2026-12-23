module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed.Erase
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed.Lower

/-! The reading of any fixed number of chains survives any fixed number of earlier chains. The loss also vanishes against a product of marked times on the earlier chains, and every dominated reading inherits it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed

open MeasureTheory Filter Set
open scoped ENNReal Topology
open LeeYang.Truncation Panel
variable {J : Type} [Fintype J] [DecidableEq J]
variable {ι : Type} {f : Filter ι} {U : Ultrafilter ι} {A : ι → Trial J}

namespace Trial
variable (A : Trial J)

/-- The loss of a reading after k chains that carry the marks in U. -/
def loss (k : ℕ) (U : Finset J) (F : (A.I → ℝ) → ℝ) :=
  ∫ r, A.product U r * (F 1 - F r) ∂A.law k

/-- A continuous nonnegative reading that decreases when radii are removed. -/
structure Falls (F : (A.I → ℝ) → ℝ) : Prop where
  cont : Continuous F
  nonneg : ∀ r, 0 ≤ r → r ≤ 1 → 0 ≤ F r
  below : ∀ r, 0 ≤ r → r ≤ 1 → F r ≤ F 1

theorem falls_joint (a : ℕ) (S : Finset J) : A.Falls (A.joint a S) :=
  ⟨mixed_cont .., fun _ h _ => mixed_nonneg _ A.ordinary _ A.double S h,
    fun _ _ h => mixed_mono _ A.ordinary _ A.double S h⟩

variable {A} {F G : (A.I → ℝ) → ℝ}
omit [Fintype J] [DecidableEq J]

theorem Falls.integrable (h : A.Falls F) (k : ℕ) (U : Finset J) :
    Integrable (fun r => A.product U r * (F 1 - F r)) (A.law k) :=
  Marks.ensemble_integrable _ A.ordinary k
    ((Marks.total_cont A.W U 1).mul (continuous_const.sub h.cont))

theorem Falls.loss_nonneg (h : A.Falls F) (k : ℕ) (U : Finset J) : 0 ≤ A.loss k U F :=
  Marks.integral_nonneg _ _ _ fun r hr hu =>
    mul_nonneg (Marks.total_nonneg A.double _ hu) (sub_nonneg.mpr (h.below r hr hu))

theorem Falls.loss_empty (h : A.Falls F) (k : ℕ) :
    A.loss k ∅ F = A.power k * F 1 - ∫ r, F r ∂A.law k := by
  have hi := Marks.ensemble_finite A.graph A.ordinary k
  simp only [loss,product,Marks.total,Finset.prod_empty,one_mul]
  rw [integral_sub (integrable_const _) (Marks.ensemble_integrable _ A.ordinary k h.cont),
    integral_const,Marks.family_real _ A.ordinary,smul_eq_mul]
  rfl

/-- One vanishing unweighted loss pays for every fixed marked product. -/
theorem Falls.loss_le (h : A.Falls F) (k : ℕ) (U : Finset J) :
    A.loss k U F ≤ Real.sqrt (A.time k (U.card*2)) * Real.sqrt (F 1 * A.loss k ∅ F) := by
  have hh := Marks.test A.graph A.ordinary k A.double A.envelope U (B := F 1)
    (f := fun r => F 1 - F r) (continuous_const.sub h.cont) (fun r hr hu =>
      ⟨sub_nonneg.mpr (h.below r hr hu),sub_le_self _ (h.nonneg r hr hu)⟩)
  refine (le_abs_self _).trans (hh.trans_eq ?_)
  simp only [loss,product,Marks.total,Finset.prod_empty,one_mul]

theorem Falls.loss_mono (h : A.Falls F) (hG : A.Falls G) {C : ℝ}
    (hh : ∀ r, 0 ≤ r → r ≤ 1 → F 1 - F r ≤ C * (G 1 - G r)) (k : ℕ) (U : Finset J) :
    A.loss k U F ≤ C * A.loss k U G := by
  rw [loss,loss,← integral_const_mul]
  refine integral_mono_ae (h.integrable k U) ((hG.integrable k U).const_mul C)
    ((Marks.ensemble_bound A.graph A.w k).mono fun r hr => ?_)
  exact (mul_le_mul_of_nonneg_left (hh r hr.1 hr.2)
    (Marks.total_nonneg A.double _ hr.2)).trans_eq (mul_left_comm ..)
end Trial

theorem Sequence.joint_bound (h : Sequence A f) (a : ℕ) (S : Finset J) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in f, (A i).joint a S 1 ≤ C := by
  choose B hB using fun T : Finset J => h.vacuum T
  choose D hD using fun T : Finset J => h.time_bound a T.card
  refine ⟨∑ T ∈ S.powerset, |D T| * |B (S \ T)|,by positivity,?_⟩
  filter_upwards [eventually_all.mpr hB,eventually_all.mpr hD] with i hb hd
  rw [(A i).joint_sum]
  refine Finset.sum_le_sum fun T _ => ?_
  have hr : 0 ≤ (A i).remainder a T (S \ T) :=
    Marks.integral_nonneg _ _ _ fun _ _ hr => mul_nonneg (Marks.total_nonneg (A i).double _ hr)
      (sub_nonneg.mpr (background_mono _ (A i).double _ hr))
  exact (sub_le_self _ hr).trans (mul_le_mul
    ((((A i).moment_bound a T).2.trans (hd T)).trans (le_abs_self _))
    ((hb (S \ T)).trans (le_abs_self _)) (Panel.background_nonneg _ (A i).double _ _) (abs_nonneg _))

theorem Sequence.several (h : Sequence A U) (a k : ℕ) (S : Finset J) :
    Tendsto (fun i => (A i).joint a S 1 - (A i).extra a k S) U (𝓝 0) := by
  have hp (m : ℕ) : Tendsto (fun i => (A i).power m) U (𝓝 1) := tendsto_pi_nhds.mp h.masses m
  have hc (T : Finset J) :
      Tendsto (fun i => (A i).moment a T - (A i).cleared a k T) U (𝓝 0) := by
    obtain ⟨C,hC⟩ := h.time_bound a (T.card*2)
    exact tiny_product hC (by simpa only [sub_self] using (hp a).sub (hp (a+k)))
      fun i => (A i).cleared_error a k T
  have hs : Tendsto (fun i => ∑ T ∈ S.powerset,
      (((A i).moment a T - (A i).cleared a k T) * (A i).read (S \ T) 1 -
        (A i).remainder a T (S \ T) + (A i).remainder (a+k) T (S \ T))) U (𝓝 0) := by
    rw [show (0:ℝ) = ∑ T ∈ S.powerset, (0:ℝ) from (Finset.sum_const_zero).symm]
    refine tendsto_finsetSum _ fun T _ => ?_
    obtain ⟨B,hB⟩ := h.vacuum_limit (S \ T)
    simpa only [zero_mul,sub_zero,add_zero] using
      (((hc T).mul hB).sub (h.discard (h.preserve _) a T)).add
        (h.discard (h.preserve _) (a+k) T)
  exact squeeze_zero (fun i => sub_nonneg.mpr ((A i).extra_bound a k S))
    (fun i => (A i).extra_loss a k S) hs

/-- Any fixed number of chains leaves the reading of a further chains unchanged. -/
theorem Sequence.add (h : Sequence A f) (a k : ℕ) (S : Finset J) :
    Tendsto (fun i => (A i).joint a S 1 - (A i).extra a k S) f (𝓝 0) :=
  (tendsto_iff_ultrafilter _ _ _).mpr fun _ hU => (h.mono hU).several a k S

/-- The same loss vanishes when the earlier chains carry any fixed marked product. -/
theorem Sequence.loss (h : Sequence A f) (a k : ℕ) (V S : Finset J) :
    Tendsto (fun i => (A i).loss k V ((A i).joint a S)) f (𝓝 0) := by
  obtain ⟨B,hB,hb⟩ := h.joint_bound a S
  obtain ⟨C,hC⟩ := h.time_bound k (V.card*2)
  have he : Tendsto (fun i => (A i).loss k ∅ ((A i).joint a S)) f (𝓝 0) := by
    refine squeeze_zero (fun i => ((A i).falls_joint a S).loss_nonneg k ∅) (fun i => ?_) (h.add a k S)
    rw [((A i).falls_joint a S).loss_empty k]
    exact sub_le_sub_right (mul_le_of_le_one_left
      (((A i).falls_joint a S).nonneg 1 zero_le_one le_rfl) ((A i).power_bound k).2) _
  have hz : Tendsto (fun i => (A i).joint a S 1 * (A i).loss k ∅ ((A i).joint a S)) f (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun i => mul_nonneg (((A i).falls_joint a S).nonneg 1
      zero_le_one le_rfl) (((A i).falls_joint a S).loss_nonneg k ∅))
      (hb.mono fun i hi => mul_le_mul_of_nonneg_right hi (((A i).falls_joint a S).loss_nonneg k ∅)) ?_
    simpa only [mul_zero] using he.const_mul B
  exact tiny_product hC hz fun i => by
    rw [abs_of_nonneg (((A i).falls_joint a S).loss_nonneg k V)]
    exact ((A i).falls_joint a S).loss_le k V

/-- A reading whose loss is dominated by that of a joint reading has the same limit. -/
theorem Sequence.dominated (h : Sequence A f) {F : ∀ i, ((A i).I → ℝ) → ℝ} {C : ℝ} {a : ℕ}
    {S : Finset J} (hF : ∀ i, (A i).Falls (F i))
    (hh : ∀ i r, 0 ≤ r → r ≤ 1 → F i 1 - F i r ≤ C * ((A i).joint a S 1 - (A i).joint a S r))
    (k : ℕ) (V : Finset J) :
    Tendsto (fun i => (A i).loss k V (F i)) f (𝓝 0) := by
  refine squeeze_zero (fun i => (hF i).loss_nonneg k V)
    (fun i => (hF i).loss_mono ((A i).falls_joint a S) (hh i) k V) ?_
  simpa only [mul_zero] using (h.loss a k V S).const_mul C

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed
end
