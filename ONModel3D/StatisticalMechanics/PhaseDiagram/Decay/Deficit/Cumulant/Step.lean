module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Near

/-! The value of a state is, up to a small error, the signed sum of the values of its successors
at a close pair, lemma 7 of research/phase-diagram/work/deficit-merge.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant

open Finset MeasureTheory Function

variable {ι Ω 𝒰 : Type} [DecidableEq ι] [MeasurableSpace Ω] {μ : Measure Ω}

namespace Tower

variable {S : Tower ι Ω μ} [Fintype ι] {H : Finset ι} {start : 𝒰 → ι → Ω → ℝ} {A : ℝ}
  {j : ℕ} {s : State ι} {D : Dress ι Ω 𝒰} {C : Finset (Option ι)} {f g : ι}

/-- The size of the part of a reading above its cut-off. -/
def tail (S : Tower ι Ω μ) (j : ℕ) : ℝ := Real.exp (-(S.deep j) / 2)

omit [DecidableEq ι] [Fintype ι] in
theorem tail_pos (S : Tower ι Ω μ) (j : ℕ) : 0 < S.tail j := Real.exp_pos _

/-- The averaged readings after the cut-off of two labels. -/
def cutPair (S : Tower ι Ω μ) (j : ℕ) (s : State ι) (D : Dress ι Ω 𝒰) (f g : ι) (u : 𝒰) :
    Option ι → Ω → ℝ :=
  update (update (S.readings D u) (some f) (S.cutRead j s D f u)) (some g) (S.cutRead j s D g u)

omit [Fintype ι] in
theorem readings_split (u : 𝒰) : S.readings (S.splitDress j s D f g) u = S.cutPair j s D f g u := by
  rw [splitDress, eval_set, eval_set, cutPair]

omit [Fintype ι] in
theorem cutPair_left (h : f ≠ g) (u : 𝒰) :
    S.cutPair j s D f g u (some f) = S.cutRead j s D f u := by
  rw [cutPair, update_of_ne (by simpa using h), update_self]

omit [Fintype ι] in
theorem cutPair_right (u : 𝒰) : S.cutPair j s D f g u (some g) = S.cutRead j s D g u := by
  rw [cutPair, update_self]

variable [IsProbabilityMeasure μ]

theorem Valid.cut_size (V : S.Valid H start A j 2 2 s D) (hS : S.Good) (i : ι) (u : 𝒰) :
    Size μ S.moments (S.moments * (4 * S.tail j * S.height s D i))
      fun ω => S.readings D u (some i) ω - S.cutRead j s D i u ω := by
  have h0 : ∫ ω, S.readings D u (some i) ω ∂μ = 0 := V.averaged_mean u i
  have h := ((V.entry i).moment u).tail (V.tame hS u (some i)) h0 (V.height_pos hS i)
    hS.moments_two (hS.deep j)
  refine (h.mono le_rfl (le_of_eq ?_) ?_)
  · unfold tail height; ring
  · have := V.height_pos hS i
    unfold height at this
    positivity

/-- The cut-off of the two labels of a close pair changes the cumulant of the block little. -/
theorem Valid.test_cut (V : S.Valid H start A j 2 2 s D) (hS : S.Good) {Z : Ω → ℝ} (hZ : S.Probe Z)
    (c : Close S.frame j s C f g) (u : 𝒰) :
    |cum μ ((S.attach Z).readings D u) C - cum μ ((S.attach Z).cutPair j s D f g u) C| ≤
      12 * S.tail j * (S.unit ^ #C * mass (S.height s D) C) := by
  have ht := S.tail_pos j
  have hm := one_pos.trans_le hS.moments_one
  have hh := V.height_pos hS
  have hl := V.card_le c.mem
  have hn : C.Nonempty := ⟨_, c.left⟩
  have tf : Tame ((S.attach Z).cutRead j s D f u) := (V.entry f).trim_tame hS u
  have tg : Tame ((S.attach Z).cutRead j s D g u) := (V.entry g).trim_tame hS u
  have e1 : cum μ ((S.attach Z).readings D u) C - cum μ (update ((S.attach Z).readings D u) (some f)
      ((S.attach Z).cutRead j s D f u)) C = cum μ (update ((S.attach Z).readings D u) (some f)
        fun ω => (S.attach Z).readings D u (some f) ω - (S.attach Z).cutRead j s D f u ω) C := by
    rw [← cum_update_sub (V.tested_tame hS hZ u) c.left (V.tested_tame hS hZ u _) tf, update_eq_self]
  set G₁ := update ((S.attach Z).readings D u) (some f) ((S.attach Z).cutRead j s D f u) with hG₁
  have tG₁ : ∀ k, Tame (G₁ k) := fun k => by
    by_cases e : k = some f
    · subst e; rw [hG₁, update_self]; exact tf
    · rw [hG₁, update_of_ne e]; exact V.tested_tame hS hZ u k
  have hgf : some g ≠ some f := fun e => c.ne (Option.some.inj e).symm
  have e2 : cum μ G₁ C - cum μ ((S.attach Z).cutPair j s D f g u) C = cum μ (update G₁ (some g)
      fun ω => (S.attach Z).readings D u (some g) ω - (S.attach Z).cutRead j s D g u ω) C := by
    rw [← cum_update_sub tG₁ c.right (V.tested_tame hS hZ u _) tg, cutPair,
      show (S.attach Z).readings D u (some g) = G₁ (some g) by rw [hG₁, update_of_ne hgf], update_eq_self]
  have scale (h : ι → ℝ) (i : ι) (x : ℝ) : (fun k => (S.moments:ℝ) * update h i (x * h i) k) =
      update (fun k => (S.moments:ℝ) * h k) i (S.moments * (x * h i)) := by
    funext k
    by_cases e : k = i
    · subst e; rw [update_self, update_self]
    · rw [update_of_ne e, update_of_ne e]
  have pos (h : ι → ℝ) (h0 : ∀ i, 0 < h i) (i : ι) {x : ℝ} (hx : 0 < x) (k : ι) :
      0 < update h i (x * h i) k := by
    by_cases e : k = i
    · subst e; rw [update_self]; exact mul_pos hx (h0 k)
    · rw [update_of_ne e]; exact h0 k
  have b1 := hS.tested_le (C := C) (pos _ hh f (mul_pos four_pos ht)) (by
    rw [scale]
    exact tested_update (V.tested hS hZ u C) ((V.tested_tame hS hZ u (some f)).sub tf)
      (mul_pos hm (mul_pos (mul_pos four_pos ht) (hh f))) (V.cut_size hS f u)) hn hl
  have f1 : Tested μ S.moments G₁ (fun k => S.moments * update (S.height s D) f
      (2 * S.height s D f) k) C := by
    rw [scale]
    refine tested_update (V.tested hS hZ u C) tf (mul_pos hm (mul_pos two_pos (hh f))) ?_
    exact ((V.entry f).trim_moment hS u).size tf (mul_pos two_pos (hh f)).le hS.moments_two
  have hh' := pos _ hh f two_pos
  have hg' : update (S.height s D) f (2 * S.height s D f) g = S.height s D g :=
    update_of_ne c.ne.symm _ _
  have b2 := hS.tested_le (C := C) (pos _ hh' g (mul_pos four_pos ht)) (by
    rw [scale, hg']
    exact tested_update f1 ((V.tested_tame hS hZ u (some g)).sub tg)
      (mul_pos hm (mul_pos (mul_pos four_pos ht) (hh g))) (V.cut_size hS g u)) hn hl
  rw [← e1, mass_scale c.left] at b1
  rw [← e2, mass_scale c.right, mass_scale c.left] at b2
  have h3 := abs_sub_le (cum μ ((S.attach Z).readings D u) C) (cum μ G₁ C) (cum μ ((S.attach Z).cutPair j s D f g u) C)
  calc _ ≤ _ := h3
    _ ≤ _ := add_le_add b1 b2
    _ = _ := by ring

theorem Valid.cut_error (V : S.Valid H start A j 2 2 s D) (hS : S.Good)
    (c : Close S.frame j s C f g) (u : 𝒰) :
    |cum μ (S.readings D u) C - cum μ (S.cutPair j s D f g u) C| ≤
      12 * S.tail j * (S.unit ^ #C * mass (S.height s D) C) :=
  V.test_cut hS hS.probe c u

omit [Fintype ι] [IsProbabilityMeasure μ] in
theorem cum_other {G : Option ι → Ω → ℝ} {B : Finset (Option ι)} {i : ι} (h : some i ∉ B)
    (F : Ω → ℝ) : cum μ (update G (some i) F) B = cum μ G B :=
  cum_congr fun k hk => update_of_ne (fun e => h (by rwa [← e])) _ _

theorem Valid.test_last (V : S.Valid H start A j 2 2 s D) (hS : S.Good) {Z : Ω → ℝ} (hZ : S.Probe Z)
    (c : Close S.frame j s C f g) (hC : State.rest C f g = ∅) [Fintype 𝒰] (a : 𝒰 → ℝ) :
    |value μ (S.attach Z).model.move (S.attach Z).extra a s.blocks D -
      value μ (S.attach Z).model.move (S.attach Z).extra a (s.last j C).blocks ((S.attach Z).lastDress j s D f g)| ≤
        (∑ u, |a u|) * (12 * S.tail j * (S.unit ^ S.label * (A * S.weight s))) := by
  rw [value, value, ← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
  rw [← mul_sub, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h := V.block_test hS hZ u c.mem (by have := S.tail_pos j; positivity) (V.test_cut hS hZ c u)
  have e : cum μ ((S.attach Z).cutPair j s D f g u) C =
      ∫ ω, (S.attach Z).cutRead j s D f u ω * (S.attach Z).cutRead j s D g u ω ∂μ := by
    have hC' : C = {some f, some g} := by
      rw [← insert_rest c.left c.right c.ne, hC, LawfulSingleton.insert_empty_eq]
    rw [hC', cum_pair (by simpa using c.ne), cutPair_left c.ne, cutPair_right]
    rw [cutPair_left c.ne]
    exact mean_centre ((V.tested_tame hS hZ u (some f)).clip _)
  rw [e, ← mul_assoc] at h
  exact h

theorem Valid.near_last (V : S.Valid H start A j 2 2 s D) (hS : S.Good)
    (c : Close S.frame j s C f g) (hC : State.rest C f g = ∅) [Fintype 𝒰] (a : 𝒰 → ℝ) :
    |value μ S.model.move S.extra a s.blocks D -
      value μ S.model.move S.extra a (s.last j C).blocks (S.lastDress j s D f g)| ≤
        (∑ u, |a u|) * (12 * S.tail j * (S.unit ^ S.label * (A * S.weight s))) :=
  V.test_last hS hS.probe c hC a

theorem Valid.test_more (V : S.Valid H start A j 2 2 s D) (hS : S.Good) {Z : Ω → ℝ} (hZ : S.Probe Z)
    (c : Close S.frame j s C f g) (hC : State.rest C f g ≠ ∅) [Fintype 𝒰] (a : 𝒰 → ℝ) :
    |value μ (S.attach Z).model.move (S.attach Z).extra a s.blocks D -
      (value μ (S.attach Z).model.move (S.attach Z).extra a (s.merge j C f).blocks ((S.attach Z).mergeDress j s D f g) -
        ∑ U ∈ State.parts C f g,
          value μ (S.attach Z).model.move (S.attach Z).extra a (s.split j C f g U).blocks ((S.attach Z).splitDress j s D f g))| ≤
        (∑ u, |a u|) * (12 * S.tail j * (S.unit ^ S.label * (A * S.weight s))) := by
  simp only [value]
  rw [sum_comm, ← sum_sub_distrib, ← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
  rw [← mul_sum, ← mul_sub, ← mul_sub, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h := V.block_test hS hZ u c.mem (by have := S.tail_pos j; positivity) (V.test_cut hS hZ c u)
  refine le_of_eq_of_le (congrArg _ (congrArg _ ?_)) h
  set P := ∏ B ∈ s.blocks.erase C, cum μ ((S.attach Z).readings D u) B
  have hG (k : Option ι) : Tame ((S.attach Z).cutPair j s D f g u k) := by
    unfold cutPair
    by_cases e : k = some g
    · subst e; rw [update_self]; exact (V.entry g).trim_tame hS u
    by_cases e' : k = some f
    · subst e'; rw [update_of_ne e, update_self]; exact (V.entry f).trim_tame hS u
    · rw [update_of_ne e, update_of_ne e']; exact V.tested_tame hS hZ u k
  have h1 := cum_merge (μ := μ) hG c.left c.right c.ne hC
    (by rw [cutPair_left c.ne]; exact mean_centre ((V.tested_tame hS hZ u (some f)).clip _))
    (by rw [cutPair_right]; exact mean_centre ((V.tested_tame hS hZ u (some g)).clip _))
  have h2 : ∏ B ∈ (s.merge j C f).blocks, cum μ ((S.attach Z).readings ((S.attach Z).mergeDress j s D f g) u) B =
      cum μ (update ((S.attach Z).cutPair j s D f g u) (some g) (centre μ fun ω =>
        (S.attach Z).cutPair j s D f g u (some f) ω * (S.attach Z).cutPair j s D f g u (some g) ω))
          (C.erase (some f)) * P := by
    rw [prod_merge _ V.family c, mergeDress, eval_set]
    congr 1
    · refine cum_congr fun k hk => ?_
      by_cases e : k = some g
      · subst e; rw [update_self, update_self, cutPair_left c.ne, cutPair_right]
      · rw [update_of_ne e, update_of_ne e, cutPair, update_of_ne e,
          update_of_ne (mem_erase.1 hk).1]
    · exact prod_congr rfl fun B hB => cum_other (other_block V.family c hB).2 _
  have h3 (U) (hU : U ∈ State.parts C f g) :
      ∏ B ∈ (s.split j C f g U).blocks, cum μ ((S.attach Z).readings ((S.attach Z).splitDress j s D f g) u) B =
        cum μ ((S.attach Z).cutPair j s D f g u) (insert (some f) U) *
          cum μ ((S.attach Z).cutPair j s D f g u) (insert (some g) (State.rest C f g \ U)) * P := by
    rw [prod_split _ V.family c hU, readings_split, ← mul_assoc]
    congr 1
    refine prod_congr rfl fun B hB => ?_
    have := other_block V.family c hB
    rw [cutPair, cum_other this.2, cum_other this.1]
  have k1 : ((S.attach Z).mergeDress j s D f g).coef = D.coef := rfl
  have k2 : ((S.attach Z).splitDress j s D f g).coef = D.coef := rfl
  rw [k1, k2, h2, sum_congr rfl fun U hU => by rw [h3 U hU], ← mul_sum, ← sum_mul, h1]
  ring

theorem Valid.near_more (V : S.Valid H start A j 2 2 s D) (hS : S.Good)
    (c : Close S.frame j s C f g) (hC : State.rest C f g ≠ ∅) [Fintype 𝒰] (a : 𝒰 → ℝ) :
    |value μ S.model.move S.extra a s.blocks D -
      (value μ S.model.move S.extra a (s.merge j C f).blocks (S.mergeDress j s D f g) -
        ∑ U ∈ State.parts C f g,
          value μ S.model.move S.extra a (s.split j C f g U).blocks (S.splitDress j s D f g))| ≤
        (∑ u, |a u|) * (12 * S.tail j * (S.unit ^ S.label * (A * S.weight s))) :=
  V.test_more hS hS.probe c hC a

end Tower

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant
end
