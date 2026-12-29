module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Moment.Word
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pass the finite-word estimate to the common space of rapidly local tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Moment

open Reference MeasureTheory Finset Filter
open scoped Classical ENNReal Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}
    {p : ℕ} {f : Hilbert q}

def price (hk : K.push q = q) (m p : ℕ) (f : Hilbert q) (j : ℕ) :=
  weight m j * lpNorm ((source hk).slice cubes j f) p q.toMeasure

def size (hk : K.push q = q) (m p : ℕ) (f : Hilbert q) :=
  ∑' j, price hk m p f j

theorem price_nonneg (hk : K.push q = q) (m p : ℕ) (f : Hilbert q) (j : ℕ) :
    0 ≤ price hk m p f j :=
  mul_nonneg (zero_le_one.trans (weight_one _ _)) lpNorm_nonneg

theorem total (hk : K.push q = q) (m p : ℕ) (hp : 2 ≤ p) (f : LocalTest.regular hk) :
    HasSum (price hk m p f.val) (size hk m p f.val) := (series hk f m p hp).hasSum

theorem continuous_price (hk : K.push q = q) (j m p : ℕ) (hp : 1 ≤ p) :
    Continuous (fun g : Hilbert q => price hk m p g j) := by
  let Q := source hk
  let S := cubes.box j
  let F := Q.slice cubes j
  have he (g : Hilbert q) :
      (source hk).slice cubes j g =
        (Hilbert.tests q).expand S (fun x => Q.average S x (F g)) := by
    change F g = Q.projection S (F g)
    rw [← Q.localize_apply]
    obtain ⟨a,ha⟩ := Q.slice_expand cubes j g
    rw [show F g = _ from ha]
    exact (Q.localize_expand (Subset.refl _) a).symm
  simp only [price,he,← toReal_eLpNorm,LocalTest.table_moment _ _ _ p hp]
  apply continuous_const.mul
  refine ENNReal.continuousOn_toReal.comp_continuous ?_ (fun _ => ENNReal.ofReal_ne_top)
  apply ENNReal.continuous_ofReal.comp
  apply Continuous.rpow_const _ (by intro x; right; positivity)
  refine continuous_finsetSum _ ?_
  intro x _
  exact continuous_const.mul (((Q.average S x).continuous.comp F.continuous).norm.pow _)

theorem size_nonneg (hk : K.push q = q) (m p : ℕ) (f : Hilbert q) :
    0 ≤ size hk m p f := tsum_nonneg (price_nonneg hk m p f)

theorem size_localize_le (hk : K.push q = q) (n m p : ℕ) (hp : 2 ≤ p)
    (f : LocalTest.regular hk) (N : ℕ) :
    ∑ i ∈ range N, price hk m p ((source hk).localize (cubes.box n) f.val) i ≤
      size hk m p f.val := by
  refine le_trans ?_ ((total hk m p hp f).summable.sum_le_tsum (range N)
    (fun i _ => price_nonneg hk m p f.val i))
  apply sum_le_sum
  intro j _
  rw [price,Sample.slice_localize]
  split
  · exact le_rfl
  have hz : ⇑(0 : Hilbert q) =ᵐ[q.toMeasure] (0 : (Site → A) → ℝ) := Lp.coeFn_zero _ _ _
  rw [← toReal_eLpNorm,eLpNorm_congr_ae hz,eLpNorm_zero,ENNReal.toReal_zero,mul_zero]
  exact price_nonneg _ _ _ _ _

theorem regular_centered (e : Estimates hk) (t : ℕ) (f : LocalTest.regular hk) :
    centered hk t f.val ∈ LocalTest.regular hk := by
  refine (LocalTest.regular hk).sub_mem ?_ ((LocalTest.regular hk).smul_mem _
    (LocalTest.regular_one e))
  induction t with
  | zero => simp
  | succ j ih =>
    rw [pow_succ']
    exact LocalTest.regular_step e ⟨_,ih⟩

theorem finite_decay (e : Estimates hk) (m p : ℕ) (hp : 2 ≤ p) :
    ∃ r C : ℝ, 0 < r ∧ r < 1 ∧ 0 ≤ C ∧ ∀ (t : ℕ) (f : LocalTest.regular hk) (N : ℕ),
      ∑ j ∈ range N, price hk m p (centered hk t f.val) j ≤
        r^t * C * size hk (input m) (2*p) f.val := by
  obtain ⟨r,C,hr,hu,hC,h⟩ := centered_estimate e m p hp
  refine ⟨r,C,hr,hu,hC,?_⟩
  intro t f N
  let g : LocalTest.rapid hk := ⟨f.val,f.property.1⟩
  let F (n : ℕ) := centered hk t (LocalTest.truncate n g).val
  have ht : Tendsto (fun n => ∑ j ∈ range N, price hk m p (F n) j) atTop
      (𝓝 (∑ j ∈ range N, price hk m p (centered hk t f.val) j)) :=
    tendsto_finsetSum _ fun j _ =>
      ((continuous_price hk j m p (by omega)).tendsto _).comp (LocalTest.centered_tendsto t g)
  apply le_of_tendsto ht
  refine Eventually.of_forall fun n => ?_
  have htr : (LocalTest.truncate n g).val =
      ∑ i ∈ range (n+1), (source hk).slice cubes i f.val :=
    ((source hk).sum_slice cubes n f.val).symm
  let X := fun i => (source hk).slice cubes i f.val
  have hcen : F n = ∑ i ∈ range (n+1), centered hk t (X i) := by
    unfold F centered
    rw [htr,map_sum,map_sum,sum_smul,sum_sub_distrib]
  let Y := fun i j => (source hk).slice cubes j (centered hk t (X i))
  have hY (i j : ℕ) : MemLp (Y i j) p q.toMeasure := by
    obtain ⟨a,ha⟩ := (source hk).slice_expand cubes j (centered hk t (X i))
    unfold Y
    rw [ha,memLp_iff,LocalTest.table_moment _ _ _ p (by omega)]
    exact ENNReal.ofReal_lt_top
  have htri (j : ℕ) :
      price hk m p (F n) j ≤ ∑ i ∈ range (n+1), price hk m p (centered hk t (X i)) j := by
    unfold price
    rw [← mul_sum,hcen,map_sum]
    refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (weight_one _ _))
    have he : (⇑(∑ i ∈ range (n+1), Y i j)) =ᵐ[q.toMeasure]
        ∑ i ∈ range (n+1), ⇑(Y i j) := Lp.coeFn_finsetSum _ _
    rw [← toReal_eLpNorm,eLpNorm_congr_ae he,toReal_eLpNorm]
    exact lpNorm_sum_le (f := fun i => ⇑(Y i j)) (fun i _ => hY i j) (by exact_mod_cast (show 1 ≤ p by omega))
  refine (sum_le_sum (fun j _ => htri j)).trans ?_
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((total hk (input m) (2*p) (by omega) f).summable.sum_le_tsum
    (range (n+1)) (fun i _ => price_nonneg _ _ _ _ _)) (by positivity : 0 ≤ r^t*C))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  obtain ⟨a,ha⟩ := (source hk).slice_expand cubes i f.val
  unfold X price
  rw [ha]
  exact h t i a N

theorem decay (e : Estimates hk) (m p : ℕ) (hp : 2 ≤ p) :
    ∃ r C : ℝ, 0 < r ∧ r < 1 ∧ 0 ≤ C ∧ ∀ (t : ℕ) (f : LocalTest.regular hk),
      size hk m p (centered hk t f.val) ≤ r^t * C * size hk (input m) (2*p) f.val := by
  obtain ⟨r,C,hr,hu,hC,h⟩ := finite_decay e m p hp
  refine ⟨r,C,hr,hu,hC,fun t f => ?_⟩
  have ht := (total hk m p hp ⟨_,regular_centered e t f⟩).tendsto_sum_nat
  exact le_of_tendsto ht (Eventually.of_forall (h t f))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Moment
end
