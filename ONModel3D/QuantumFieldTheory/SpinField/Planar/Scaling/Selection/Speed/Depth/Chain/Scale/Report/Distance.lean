module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Law
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! The polynomially weighted strong distance of two finite-cylinder
reports. The numerator uses the symmetric mixture of the two laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report

open Filter Finset Reference
open Meet (Pair contrast)
open Meet.Reading (record)
open scoped Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

private theorem abs_contrast_le_one {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |contrast x y| ≤ 1 := by
  rw [contrast, abs_div, abs_of_nonneg (add_nonneg hx hy)]
  by_cases h : x + y = 0
  · rw [h, div_zero]
    exact zero_le_one
  apply (div_le_iff₀ (lt_of_le_of_ne (add_nonneg hx hy) (Ne.symm h))).mpr
  simpa only [one_mul, abs_of_nonneg hx, abs_of_nonneg hy] using abs_sub x y

private theorem record_bounds (k : ℕ) (p q : Letters A) (B : Finset Site) :
    0 ≤ (record p q B).moment k ∧ (record p q B).moment k ≤ 1 := by
  let P := record p q B
  have hm (x : P.Ω) (hx : x ∈ P.atoms) : 0 ≤ (P.p x + P.q x) / 2 :=
    div_nonneg (add_nonneg (P.left x hx) (P.right x hx)) zero_le_two
  refine ⟨sum_nonneg fun x hx => mul_nonneg (hm x hx) (pow_nonneg (abs_nonneg _) _), ?_⟩
  calc
    P.moment k ≤ ∑ x ∈ P.atoms, (P.p x + P.q x) / 2 :=
      sum_le_sum fun x hx => mul_le_of_le_one_right (hm x hx) (pow_le_one₀ (abs_nonneg _)
        (abs_contrast_le_one (P.left x hx) (P.right x hx)))
    _ = 1 := by
      simp only [P, record, ← sum_div, sum_add_distrib, Meet.Reading.total]
      norm_num

private abbrev term (k a : ℕ) (p q : Letters A) (n : ℕ) :=
  ((record p q (box n)).moment k) ^ ((k : ℝ)⁻¹) / (1 + (n : ℝ)) ^ a

def distance (k a : ℕ) (p q : Letters A) : ℝ :=
  ⨆ n : ℕ, ((record p q (box n)).moment k) ^ ((k : ℝ)⁻¹) / (1 + (n : ℝ)) ^ a

private theorem term_le_tail (k a : ℕ) (p q : Letters A) (n : ℕ) :
    term k a p q n ≤ ((1 + (n : ℝ)) ^ a)⁻¹ := by
  rw [← one_div]
  obtain ⟨h₀, h₁⟩ := record_bounds k p q (box n)
  exact div_le_div_of_nonneg_right (Real.rpow_le_one h₀ h₁ (inv_nonneg.mpr (Nat.cast_nonneg k)))
    (by positivity)

private theorem term_le_one (k a : ℕ) (p q : Letters A) (n : ℕ) : term k a p q n ≤ 1 := by
  have h : (1 : ℝ) ≤ 1 + (n : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
  exact (term_le_tail k a p q n).trans (inv_le_one_of_one_le₀ (one_le_pow₀ h))

private theorem bounded (k a : ℕ) (p q : Letters A) : BddAbove (Set.range (term k a p q)) :=
  ⟨1, Set.forall_mem_range.mpr (term_le_one k a p q)⟩

theorem distance_nonneg (k a : ℕ) (p q : Letters A) : 0 ≤ distance k a p q :=
  le_ciSup_of_le (bounded k a p q) 0
    (div_nonneg (Real.rpow_nonneg (record_bounds k p q (box 0)).1 _) (by positivity))

theorem distance_le_one (k a : ℕ) (p q : Letters A) : distance k a p q ≤ 1 :=
  ciSup_le (term_le_one k a p q)

theorem moment_le {k : ℕ} (hk : 0 < k) (a : ℕ) (p q : Letters A) (n : ℕ) :
    (record p q (box n)).moment k ≤ ((1 + (n : ℝ)) ^ a * distance k a p q) ^ k := by
  have ht : term k a p q n ≤ distance k a p q := le_ciSup (bounded k a p q) n
  have h := (div_le_iff₀ (by positivity : 0 < (1 + (n : ℝ)) ^ a)).mp ht
  have hm := (record_bounds k p q (box n)).1
  calc
    _ = (((record p q (box n)).moment k) ^ ((k : ℝ)⁻¹)) ^ k :=
      (Real.rpow_inv_natCast_pow hm hk.ne').symm
    _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hm _) (by simpa only [mul_comm] using h) k

variable {ι : Type*} {l : Filter ι} {p q : ι → Letters A} {u : Letters A}

omit [MeasurableSingletonClass A] in
private theorem record_zero {k : ℕ} (hk : 0 < k) (B : Finset Site) (hu : ∀ x, 0 < entries u B x)
    (hp : ∀ x, Tendsto (fun s => entries (p s) B x) l (𝓝 (entries u B x)))
    (hq : ∀ x, Tendsto (fun s => entries (q s) B x) l (𝓝 (entries u B x))) :
    Tendsto (fun s => (record (p s) (q s) B).moment k) l (𝓝 0) := by
  classical
  change Tendsto (fun s => ∑ x : ↥B → A,
    (entries (p s) B x + entries (q s) B x) / 2 *
      |contrast (entries (p s) B x) (entries (q s) B x)| ^ k) l (𝓝 0)
  rw [← sum_const_zero (s := (univ : Finset (↥B → A))) (M := ℝ)]
  refine tendsto_finsetSum _ fun x _ => ?_
  have hpos := add_pos (hu x) (hu x)
  have hc := ((hp x).sub (hq x)).div ((hp x).add (hq x)) hpos.ne'
  have h := (((hp x).add (hq x)).div_const 2).mul (hc.abs.pow k)
  simpa only [contrast, Pi.div_apply, sub_self, zero_div, abs_zero, zero_pow hk.ne', mul_zero] using h

theorem distance_zero {k a : ℕ} (hk : 0 < k) (ha : 0 < a)
    (hu : ∀ B x, 0 < entries u B x)
    (hp : ∀ B x, Tendsto (fun s => entries (p s) B x) l (𝓝 (entries u B x)))
    (hq : ∀ B x, Tendsto (fun s => entries (q s) B x) l (𝓝 (entries u B x))) :
    Tendsto (fun s => distance k a (p s) (q s)) l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun b hb => .of_forall fun s => hb.trans_le
    (distance_nonneg k a (p s) (q s)), ?_⟩
  intro ε hε
  have hnat : Tendsto (fun n : ℕ => 1 + (n : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_left zero_le_one) tendsto_natCast_atTop_atTop
  have htail : Tendsto (fun n : ℕ => ((1 + (n : ℝ)) ^ a)⁻¹) atTop (𝓝 0) :=
    ((tendsto_pow_atTop ha.ne').comp hnat).inv_tendsto_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.1 (htail.eventually_le_const (half_pos hε))
  have hsmall (n : ℕ) : Tendsto (fun s => term k a (p s) (q s) n) l (𝓝 0) := by
    have hk₀ : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
    have h := (Real.continuous_rpow_const (inv_nonneg.mpr hk₀.le)).continuousAt.tendsto.comp
      (record_zero hk (box n) (hu _) (hp _) (hq _))
    simpa only [Function.comp_def, Real.zero_rpow (inv_ne_zero hk₀.ne'), zero_div] using
      h.div_const ((1 + (n : ℝ)) ^ a)
  filter_upwards [(eventually_all_finset (range N)).mpr fun n _ =>
    (hsmall n).eventually_le_const (half_pos hε)] with s hs
  apply lt_of_le_of_lt (ciSup_le fun n => ?_) (half_lt_self hε)
  by_cases hn : n < N
  · exact hs n (mem_range.mpr hn)
  · exact (term_le_tail k a (p s) (q s) n).trans (hN n (le_of_not_gt hn))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report
end
