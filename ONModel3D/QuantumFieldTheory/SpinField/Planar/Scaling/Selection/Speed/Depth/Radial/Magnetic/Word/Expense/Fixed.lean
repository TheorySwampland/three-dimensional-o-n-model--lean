module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Production.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Load
import Mathlib.Tactic.Positivity

/-! On the finite initial depths, bounded coefficients suffice for every fixed test. Strictly positive report channels provide their own uniform floor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense

set_option maxHeartbeats 1000000

open Critical Filter Finset Reference TreeJet WordJet PowerSeries
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (extentBox thickness shell Index axis)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m g s j k n : ℕ} {K : Channel (width m) A} {w : List Signal.Mark}
    {U : ℤ → Expansion ℕ A X} {l : Filter ℕ} {S : Finset Site}
    {mark : Fin 2 → A → ℝ} {δ M : ℝ}
local notation "Y" => shell m g (thickness 4 j)
local notation "V" => Survey.sites K Y w

namespace Fixed

theorem aggregate {ι : Type} (t : Finset ι) (P : ι → ℝ → ℕ → Prop)
    (hm : ∀ i s, Monotone fun M => P i M s)
    (h : ∀ i ∈ t, ∃ M ≥ (1:ℝ), ∀ᶠ s in l, P i M s) :
    ∃ M ≥ (1:ℝ), ∀ᶠ s in l, ∀ i ∈ t, P i M s := by
  induction t using Finset.induction_on with
  | empty => exact ⟨1,le_rfl,Eventually.of_forall fun _ _ hi => (notMem_empty _ hi).elim⟩
  | @insert i t _ ih =>
    obtain ⟨M,hM,he⟩ := h i (mem_insert_self ..)
    obtain ⟨N,hN,hd⟩ := ih fun j hj => h j (mem_insert_of_mem hj)
    refine ⟨max M N,hM.trans (le_max_left ..),?_⟩
    filter_upwards [he,hd] with s hs ht j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact hm _ s (le_max_left ..) hs
    exact hm _ s (le_max_right ..) (ht j hj)

theorem ray {v : ℕ → FormalMultilinearSeries ℝ X ℝ} (h : Meet.BoundedCoeff l v) (k : ℕ) :
    ∃ M ≥ (0:ℝ), ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 → testNorm k 1 (Profile.ray (v s) x) ≤ M := by
  choose c hc he using fun i => (h i).exists_pos
  refine ⟨∑ i ∈ range (k+1), c i,sum_nonneg fun i _ => (hc i).le,?_⟩
  filter_upwards [(eventually_all_finset (range (k+1))).mpr (fun i _ => (he i).bound)]
    with s hs x hx
  simp only [testNorm,radius_eq,realNorm_eq,Profile.ray,coeff_mk,abs_one,one_pow,mul_one]
  refine sum_le_sum fun i hi => ?_
  have ht : ‖v s i‖ ≤ c i := by simpa using hs i hi
  rw [← Real.norm_eq_abs]
  exact (Meet.term_bound v i (fun _ => x) s).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)).trans ht)

theorem test (h : ∀ i S w, Meet.BoundedCoeff l (U i S w)) (i : ℤ)
    (f : (↥S → A) → ℝ) (k : ℕ) :
    ∃ M ≥ (0:ℝ), ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 → testNorm k 1 (Profile.test U s i f x) ≤ M := by
  choose c hc he using fun w => ray (h i S w) k
  refine ⟨∑ w, |f w| * c w,sum_nonneg fun w _ => mul_nonneg (abs_nonneg _) (hc w),?_⟩
  filter_upwards [eventually_all.mpr he] with s hs x hx
  exact (map_sum_le_sum ..).trans (sum_le_sum fun w _ =>
    (scaled ..).trans (mul_le_mul_of_nonneg_left (hs w x hx) (abs_nonneg _)))

theorem floor [Nonempty A] (f : (↥S → A) → ℝ) (hf : ∀ w, 0 < f w) :
    ∃ c > (0:ℝ), ∀ {U : ℤ → Expansion ℕ A X} {s i}, Baseline U s i →
      c ≤ Profile.base (Profile.test U s i f) := by
  let c := univ.inf' univ_nonempty f
  have hc : 0 < c := (lt_inf'_iff _).mpr (fun w _ => hf w)
  refine ⟨c,hc,?_⟩
  intro U s i h
  rw [Profile.base,Profile.test_zero]
  calc
    c = c * ∑ w, Selection.Path.origin (U i S w s) := by rw [h.2,mul_one]
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum fun w hw => mul_le_mul_of_nonneg_right (inf'_le _ hw) (h.1 _ _).le

theorem unit (h : ∀ i S w, Meet.BoundedCoeff l (U i S w)) (i : ℤ)
    (f : (↥S → A) → ℝ) (k : ℕ) (hδ : 0 < δ) :
    ∃ M ≥ (0:ℝ), ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 →
      δ ≤ Profile.base (Profile.test U s i f) →
      testNorm k 1 (Profile.unitSeries (Profile.test U s i f) x) ≤ M := by
  obtain ⟨M,hM,he⟩ := test h i f k
  refine ⟨δ⁻¹*M,by positivity,?_⟩
  filter_upwards [he] with s hs x hx hb
  have hp := hδ.trans_le hb
  rw [Profile.unitSeries,ite_eq_right hp.ne']
  refine (scaled ..).trans ?_
  rw [abs_of_pos (inv_pos.mpr hp)]
  exact mul_le_mul (by simpa only [one_div] using one_div_le_one_div_of_le hδ hb) (hs x hx) (apply_nonneg ..) (by positivity)

end Fixed

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense
end
