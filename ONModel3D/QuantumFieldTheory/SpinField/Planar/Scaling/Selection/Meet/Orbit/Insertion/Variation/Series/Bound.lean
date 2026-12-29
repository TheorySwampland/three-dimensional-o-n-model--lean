module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Series.Increment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A local increment contributes only finitely many slices. Its weighted
cost and its Hilbert norm have summable spatial majorants. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation

open Reference Reference.LocalTest MeasureTheory Filter Finset
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology Classical ENNReal

open Restart.Layer
open Reading.Orbit renaming weight → stageWeight

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {r : ℕ} {K : Channel (width r) A} {hk : K.push q = q}

open Recovery.Layer.Band.Tree (combine)

variable {u : ℕ → Site → regular hk}

theorem majorant {p d : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (M : regular hk → ℝ) (h₀ : M 0 = 0)
    (ha : ∀ f g, M (f+g) ≤ M f + M g)
    (hl : ∀ n f, Supported (cubes.box (n+1)) f →
      M f ≤ B * (stageWeight d n * moment p f))
    (hs : ∀ n x, Supported (cubes.box n) (u n x))
    (hz : ∀ n x, x ∉ box (combine n r) → u n x = 0)
    (hv : Summable fun a : ℕ × Site => stageWeight d a.1 * moment p (increment u a.1 a.2)) :
    ∃ D : Site → ℝ, Summable D ∧ ∀ n x, M (u n x) ≤ D x := by
  let F (n : ℕ) (x : Site) := stageWeight d n * moment p (increment u n x)
  have h₁ : Summable fun x => M (u 0 x) := by
    refine summable_of_ne_finset_zero (s := box (combine 0 r)) fun x hx => ?_
    rw [hz 0 x hx,h₀]
  refine ⟨fun x => M (u 0 x) + B * ∑' n, F n x,
    h₁.add (hv.prod_symm.prod.mul_left B),fun n x => ?_⟩
  have h₂ : Summable fun n => F n x := hv.prod_symm.prod_factor x
  have hi : M (u n x) ≤ M (u 0 x) + B * ∑ j ∈ range n, F j x := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hσ := (hs (n+1) x).sub ((hs n x).mono (cubes.increase (Nat.le_succ n)))
      have ht := ha (u n x) (increment u n x)
      rw [increment,add_comm,sub_add_cancel] at ht
      rw [sum_range_succ,mul_add,← add_assoc]
      exact ht.trans (add_le_add ih (hl n _ hσ))
  exact hi.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (h₂.sum_le_tsum (range n) (fun _ _ =>
      mul_nonneg (zero_le_one.trans (weight_one ..)) (moment_nonneg ..))) hB))

variable {m p n : ℕ}

theorem local_size (hp : 2 ≤ p) {f : regular hk} (hs : Supported (cubes.box (n+1)) f) :
    Moment.size hk m p f.val ≤ (4 * 2^m) * (stageWeight (m+1) n * moment p f) := by
  have hz (j : ℕ) (hj : j ∉ range (n+1+1)) : Moment.price hk m p f.val j = 0 := by
    unfold Moment.price
    have he := (source hk).slice_localize cubes (n+1) j f.val
    rw [ite_eq_right (fun h => hj (mem_range.mpr (Nat.lt_succ_iff.mpr h)))] at he
    change (source hk).localize _ f.val = _ at hs
    rw [hs] at he
    rw [he,← toReal_eLpNorm,eLpNorm_congr_ae (Lp.coeFn_zero ..),
      toReal_eLpNorm,lpNorm_zero,mul_zero]
  rw [Moment.size,tsum_eq_sum hz]
  have hm := moment_nonneg p f
  refine (sum_le_card_nsmul _ _ (stageWeight m (n+1) * (2 * moment p f)) ?_).trans ?_
  · intro j hj
    have hw : stageWeight m j ≤ stageWeight m (n+1) := by
      exact pow_le_pow_left₀ (by positivity) (add_le_add
        (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hj))) le_rfl) _
    exact mul_le_mul hw (Moment.slice_moment hk j (regular_moment f p) (by omega)).2
      lpNorm_nonneg (zero_le_one.trans (weight_one ..))
  rw [card_range,nsmul_eq_mul]
  have hd : ((n+1+1:ℕ):ℝ) ≤ 2 * ((n:ℝ)+1) := by push_cast; linarith
  have hw := compare_weight m (n := n+1) (j := n) (D := 1) (by simp)
  norm_num only [Nat.cast_one,one_add_one_eq_two] at hw
  refine (mul_le_mul hd (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ 2 * moment p f))
    (mul_nonneg (zero_le_one.trans (weight_one ..)) (by positivity)) (by positivity)).trans_eq ?_
  unfold stageWeight
  rw [pow_succ]
  ring

theorem size_add (m : ℕ) (hp : 2 ≤ p) (f g : regular hk) :
    Moment.size hk m p (f+g).val ≤ Moment.size hk m p f.val + Moment.size hk m p g.val := by
  refine le_of_tendsto ((Moment.total hk m p hp (f+g)).tendsto_sum_nat) ?_
  filter_upwards with N
  refine le_trans ?_ (((Moment.total hk m p hp f).summable.add
    (Moment.total hk m p hp g).summable).sum_le_tsum (range N)
      (fun j _ => add_nonneg (Moment.price_nonneg ..) (Moment.price_nonneg ..)) |>.trans_eq ?_)
  · refine sum_le_sum fun j _ => ?_
    simp only [Moment.price,Submodule.coe_add,map_add,← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (weight_one ..))
    rw [← toReal_eLpNorm,eLpNorm_congr_ae (Lp.coeFn_add ..),toReal_eLpNorm]
    exact lpNorm_add_le (Moment.slice_moment hk j (regular_moment f p)
      (by omega : 1 ≤ p)).1 (by exact_mod_cast (by omega : 1 ≤ p))
  exact (Moment.total hk m p hp f).summable.tsum_add (Moment.total hk m p hp g).summable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation
end
