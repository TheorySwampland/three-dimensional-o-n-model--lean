module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Increment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Commute
import Mathlib.Tactic.Positivity

/-! The stationary single-site expectation of a word has an exponential spatial tail. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}
open Letter.Reverse.Events (head tail)

theorem single (e : Estimates hk) (i : Site) (x : ↥({i} : Finset Site) → A) :
    let Q := source hk
    let f := (Hilbert.tests q).word {i} x
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n in atTop,
      ‖condition q i f - Q.localize (cubes.box n) (condition q i f)‖ ≤ D * (Real.sqrt e.s)^n := by
  intro Q f
  obtain ⟨j,hj⟩ := cubes.cover {i}
  obtain ⟨D,hD,ht⟩ := posterior_tail e (K.support {i}) (fun y => ((K.block {i} y).mass x)⁻¹)
  refine ⟨Real.sqrt D,Real.sqrt_nonneg _,?_⟩
  filter_upwards [ht,eventually_ge_atTop j] with n hn h
  have hi := singleton_subset_iff.mp (hj.trans (cubes.increase h))
  refine (puncture_bound hk i n f).trans (le_of_sq_le_sq ?_ (by positivity))
  rw [mul_pow,Real.sq_sqrt hD,pow_right_comm,Real.sq_sqrt e.space_pos.le]
  have hu := ((puncture_limit hk i f).sub_const (Q.localize (puncture i n) f)).norm.pow 2
  refine le_of_tendsto hu ?_
  filter_upwards [eventually_ge_atTop n] with N hN
  exact (compare_square hk (cubes.increase hN) hi x).trans (hn N hN)

omit [Nonempty A] in
theorem inserted (i : Site) {S : Finset Site} (h : i ∉ S) (x : ↥(insert i S) → A) :
    (Hilbert.tests q).word (insert i S) x =
      cut S (tail i S x) ((Hilbert.tests q).word {i} (head i S x)) := by
  rw [← cut_one {i} _,← insert_cut h,adjoin_eq,cut_one]

theorem word_tail (e : Estimates hk) (i : Site) :
    let Q := source hk
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n in atTop, ∀ S : Finset Site, S ⊆ cubes.box n → ∀ x,
      let f := condition q i ((Hilbert.tests q).word S x)
      ‖f - Q.localize (cubes.box n) f‖ ≤ D * (Real.sqrt e.s)^n := by
  intro Q
  choose d hd ht using single e i
  let D := ∑ x, d x
  have hD : 0 ≤ D := Finset.sum_nonneg fun x _ => hd x
  refine ⟨D,hD,?_⟩
  filter_upwards [eventually_all.mpr ht] with n hn
  intro S hS x
  by_cases hi : i ∈ S
  · obtain ⟨T,hT,rfl⟩ : ∃ T : Finset Site, i ∉ T ∧ S = insert i T :=
      ⟨S.erase i,notMem_erase _ _,(insert_erase hi).symm⟩
    dsimp only
    rw [inserted i hT,condition_cut hT,cut_localize hk ((subset_insert i T).trans hS)]
    let u := condition q i ((Hilbert.tests q).word {i} (head i T x))
    change ‖restrict q T (tail i T x) u - restrict q T (tail i T x)
      (Q.localize (cubes.box n) u)‖ ≤ _
    rw [← map_sub]
    refine (cut_le T (tail i T x) _).trans ((hn (head i T x)).trans ?_)
    exact mul_le_mul_of_nonneg_right (single_le_sum (fun y _ => hd y) (mem_univ _)) (by positivity)
  dsimp only
  have hz := (Submodule.starProjection_eq_self_iff.mpr
    (window_mono hS (window_word (q := q) S x)))
  rw [window_apply hk] at hz
  rw [condition_word hi,hz,sub_self,norm_zero]
  positivity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
