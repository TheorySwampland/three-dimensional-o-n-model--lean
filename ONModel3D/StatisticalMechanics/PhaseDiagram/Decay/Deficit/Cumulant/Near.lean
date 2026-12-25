module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Value

/-! The readings after a close pair, lemma 7 of research/phase-diagram/work/deficit-merge.md:
the block ends, the pair merges, or the block splits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant

open Finset MeasureTheory Function

variable {ι Ω 𝒰 : Type} [DecidableEq ι] [MeasurableSpace Ω] {μ : Measure Ω}

theorem eval_set (S : Tower ι Ω μ) (D : Dress ι Ω 𝒰) (i : ι) (F : 𝒰 → Ω → ℝ) (a : ℝ) (m : ℕ)
    (u : 𝒰) : S.readings (D.set i F a m) u = update (S.readings D u) (some i) (F u) := by
  funext k
  cases k with
  | none => rfl
  | some k =>
    by_cases e : k = i
    · subst e
      simp only [Tower.readings, Dress.eval, Dress.set, update_self, avg_single]
    · rw [update_of_ne (by simpa using e)]
      simp only [Tower.readings, Dress.eval, Dress.set, update_of_ne e]

theorem load_update {m : ι → ℕ} {C : Finset (Option ι)} {i : ι} (hi : some i ∈ C) (x : ℕ) :
    load (update m i (x + m i)) C = x + load m C := by
  rw [load, ← add_sum_erase _ _ hi, load, ← add_sum_erase _ _ hi, Option.elim, Option.elim,
    update_self, add_assoc]
  congr 2
  refine sum_congr rfl fun k hk => ?_
  cases k with
  | none => rfl
  | some k => exact update_of_ne (fun e => (mem_erase.1 hk).1 (by rw [e])) _ _

theorem load_congr {m : ι → ℕ} {C : Finset (Option ι)} {i : ι} (hi : some i ∉ C) (x : ℕ) :
    load (update m i x) C = load m C := by
  refine sum_congr rfl fun k hk => ?_
  cases k with
  | none => rfl
  | some k => exact update_of_ne (fun e => hi (by rwa [← e])) _ _

namespace Tower

variable {S : Tower ι Ω μ} [Fintype ι] {H : Finset ι} {start : 𝒰 → ι → Ω → ℝ} {A : ℝ}
  {j : ℕ} {s : State ι} {D : Dress ι Ω 𝒰} {C : Finset (Option ι)} {f g : ι}

omit [Fintype ι] in
theorem pay_pos (hS : S.Good) (l : ℕ) : 0 < S.pay l := by
  have h1 := hS.cut l
  have h2 := hS.norm
  unfold pay; positivity

omit [DecidableEq ι] in
/-- A recorded edge costs its price. -/
theorem weight_record (hj : j ≤ S.last) (B : Finset (Finset (Option ι))) :
    S.weight ⟨B, s.time, record s.edge j⟩ = S.pay j * S.weight s := by
  have hj' : j ∈ range (S.last + 1) := mem_range.2 (by omega)
  simp only [weight]
  rw [← mul_prod_erase _ _ hj', ← mul_prod_erase _ (fun l => S.pay l ^ s.edge l) hj', record,
    update_self, pow_succ', ← mul_assoc, ← mul_assoc]
  rw [prod_congr rfl fun l hl => by rw [update_of_ne (mem_erase.1 hl).1]]

omit [Fintype ι] in
theorem other_block (hs : Family s.blocks) (c : Close S.frame j s C f g) {B : Finset (Option ι)}
    (hB : B ∈ s.blocks.erase C) : some f ∉ B ∧ some g ∉ B := by
  have h := hs.disjoint (mem_erase.1 hB).2 c.mem (mem_erase.1 hB).1
  exact ⟨fun k => disjoint_left.1 h k c.left, fun k => disjoint_left.1 h k c.right⟩

/-- The cut-off reading of a label of the state. -/
def cutRead (S : Tower ι Ω μ) (j : ℕ) (s : State ι) (D : Dress ι Ω 𝒰) (i : ι) (u : 𝒰) : Ω → ℝ :=
  S.trim j (s.time i) (D.lip i) (D.filter i) (fun u => D.read u i) u

/-- The readings after a splitting. -/
def splitDress (S : Tower ι Ω μ) (j : ℕ) (s : State ι) (D : Dress ι Ω 𝒰) (f g : ι) :
    Dress ι Ω 𝒰 :=
  (D.set f (S.cutRead j s D f) (2 * S.norm * D.lip f) (D.count f)).set g (S.cutRead j s D g)
    (2 * S.norm * D.lip g) (D.count g)

/-- The readings after a merging. -/
def mergeDress (S : Tower ι Ω μ) (j : ℕ) (s : State ι) (D : Dress ι Ω 𝒰) (f g : ι) :
    Dress ι Ω 𝒰 :=
  D.set g (fun u => centre μ fun ω => S.cutRead j s D f u ω * S.cutRead j s D g u ω)
    (8 * S.cut j * S.norm ^ 2 * D.lip f * D.lip g * S.size (s.time f)) (D.count f + D.count g)

/-- The readings after the end of a block. -/
def lastDress (S : Tower ι Ω μ) (j : ℕ) (s : State ι) (D : Dress ι Ω 𝒰) (f g : ι) :
    Dress ι Ω 𝒰 :=
  { D with coef := fun u => D.coef u * ∫ ω, S.cutRead j s D f u ω * S.cutRead j s D g u ω ∂μ }

theorem cutRead_same (V : S.Valid H start A j 2 2 s D) (hf : f ∉ H) (u u' : 𝒰) :
    S.cutRead j s D f u = S.cutRead j s D f u' := by
  simp only [cutRead, trim, V.same f hf u u']

variable [IsProbabilityMeasure μ]

theorem Valid.split (V : S.Valid H start A j 2 2 s D) (hS : S.Good) (hj : j ≤ S.last)
    (c : Close S.frame j s C f g) (hf : f ∉ H) (hg : g ∉ H) {U : Finset (Option ι)}
    (hU : U ∈ State.parts C f g) :
    S.Valid H start A j 2 2 (s.split j C f g U) (S.splitDress j s D f g) := by
  have hfg : f ≠ g := c.ne
  have hn := one_pos.trans_le hS.norm
  have hc : update (update D.count f (D.count f)) g (D.count g) = D.count := by
    rw [update_eq_self, update_eq_self]
  have hh : S.height (s.split j C f g U) (S.splitDress j s D f g) =
      update (update (S.height s D) f (2 * S.norm * S.height s D f)) g
        (2 * S.norm * update (S.height s D) f (2 * S.norm * S.height s D f) g) := by
    funext i
    rw [update_of_ne hfg.symm]
    by_cases e : i = g
    · subst e; simp only [height, splitDress, Dress.set, State.split, update_self]; ring
    by_cases e' : i = f
    · subst e'; simp only [height, splitDress, Dress.set, State.split, update_self, update_of_ne e]; ring
    · simp only [height, splitDress, Dress.set, State.split, update_of_ne e, update_of_ne e']
  refine ⟨(Step.split c hU).family V.family, fun i => ?_, ?_, fun u => ?_, fun i hi u => ?_,
    fun i hi u u' => ?_, V.coef⟩
  · by_cases e : i = g
    · subst e
      simpa only [splitDress, Dress.set, State.split, cutRead, update_self] using (V.entry i).trim hS
    by_cases e' : i = f
    · subst e'
      simpa only [splitDress, Dress.set, State.split, cutRead, update_self, update_of_ne e] using
        (V.entry i).trim hS
    · simpa only [splitDress, Dress.set, State.split, update_of_ne e, update_of_ne e'] using
        V.entry i
  · refine le_trans (le_of_eq ?_) V.total
    simp only [splitDress, Dress.set, hc]
    rw [sum_split _ V.family c hU, sum_block _ c, ← add_assoc]
    congr 1
    rw [load, load, ← sum_union (c.disjoint hU), c.union hU, load]
  · have h1 := V.budget u
    have h2 : 0 ≤ |D.coef u| * ∏ C ∈ s.blocks, mass (S.height s D) C :=
      mul_nonneg (abs_nonneg _) (prod_nonneg fun B _ => (mass_pos fun i _ => V.height_pos hS i).le)
    rw [prod_split _ V.family c hU, hh, ← mul_assoc (mass _ (insert (some f) U))]
    have h3 (B) (hB : B ∈ s.blocks.erase C) := other_block V.family c hB
    rw [prod_congr rfl fun B hB => by rw [mass_update (h3 B hB).2, mass_update (h3 B hB).1],
      show ∀ h : ι → ℝ, mass h (insert (some f) U) * mass h (insert (some g)
        (State.rest C f g \ U)) = mass h C from fun h => by
          rw [mass, mass, ← prod_union (c.disjoint hU), c.union hU, mass],
      mass_scale c.right, mass_scale c.left, State.split, weight_record hj]
    rw [prod_block _ c] at h1 h2
    have h4 : 2 * S.norm * (2 * S.norm) ≤ S.pay j := by
      unfold pay; nlinarith [hS.cut j, sq_nonneg S.norm]
    calc |D.coef u| * (2 * S.norm * (2 * S.norm * mass (S.height s D) C) *
          ∏ B ∈ s.blocks.erase C, mass (S.height s D) B) =
        2 * S.norm * (2 * S.norm) * (|D.coef u| * (mass (S.height s D) C *
          ∏ B ∈ s.blocks.erase C, mass (S.height s D) B)) := by ring
      _ ≤ S.pay j * (A * S.weight s) := mul_le_mul h4 h1 h2 (pay_pos hS j).le
      _ = _ := by ring
  · have e : i ≠ f := fun e => hf (e ▸ hi)
    have e' : i ≠ g := fun e => hg (e ▸ hi)
    simpa only [splitDress, Dress.set, update_of_ne e, update_of_ne e'] using V.keep i hi u
  · by_cases e : i = g
    · subst e; simpa only [splitDress, Dress.set, update_self] using cutRead_same V hg u u'
    by_cases e' : i = f
    · subst e'
      simpa only [splitDress, Dress.set, update_self, update_of_ne e] using cutRead_same V hf u u'
    · simpa only [splitDress, Dress.set, update_of_ne e, update_of_ne e'] using V.same i hi u u'

theorem Valid.merge (V : S.Valid H start A j 2 2 s D) (hS : S.Good) (hj : j ≤ S.last)
    (c : Close S.frame j s C f g) (hf : f ∉ H) (hg : g ∉ H) (hC : State.rest C f g ≠ ∅) :
    S.Valid H start A j 2 2 (s.merge j C f) (S.mergeDress j s D f g) := by
  have hfg : f ≠ g := c.ne
  have hn := one_pos.trans_le hS.norm
  have hg' : some g ∈ C.erase (some f) :=
    mem_erase.2 ⟨fun e => hfg (Option.some.inj e).symm, c.right⟩
  have hfh := V.height_pos hS f
  have hh : S.height (s.merge j C f) (S.mergeDress j s D f g) = update (S.height s D) g
      (8 * S.cut j * S.norm * S.height s D f * S.height s D g) := by
    funext i
    by_cases e : i = g
    · subst e; simp only [height, mergeDress, Dress.set, State.merge, update_self]; ring
    · simp only [height, mergeDress, Dress.set, State.merge, update_of_ne e]
  refine ⟨(Step.merge c hC).family V.family, fun i => ?_, ?_, fun u => ?_, fun i hi u => ?_,
    fun i hi u u' => ?_, V.coef⟩
  · by_cases e : i = g
    · subst e
      simpa only [mergeDress, Dress.set, State.merge, cutRead, update_self] using
        (V.entry f).product (V.entry i) hS c.time fun k => (c.near k).trans (hS.near j)
    · simpa only [mergeDress, Dress.set, State.merge, update_of_ne e] using V.entry i
  · refine le_trans (le_of_eq ?_) V.total
    simp only [mergeDress, Dress.set]
    rw [sum_merge _ V.family c, sum_block _ c, load_update hg',
      sum_congr rfl fun B hB => load_congr (other_block V.family c hB).2 _]
    congr 1
    exact add_sum_erase C (fun k => k.elim 1 D.count) c.left
  · have h1 := V.budget u
    have h2 : 0 ≤ |D.coef u| * ∏ C ∈ s.blocks, mass (S.height s D) C :=
      mul_nonneg (abs_nonneg _) (prod_nonneg fun B _ => (mass_pos fun i _ => V.height_pos hS i).le)
    rw [prod_merge _ V.family c, hh]
    rw [prod_congr rfl fun B hB => mass_update (other_block V.family c hB).2 _, mass_scale hg',
      State.merge, weight_record hj]
    rw [prod_block _ c] at h1 h2
    have h3 : mass (S.height s D) C = S.height s D f * mass (S.height s D) (C.erase (some f)) :=
      (mul_prod_erase C (fun k => k.elim 1 (S.height s D)) c.left).symm
    have h4 : 8 * S.cut j * S.norm ≤ S.pay j := by
      unfold pay; nlinarith [hS.cut j, hS.norm, mul_pos (one_pos.trans_le (hS.cut j)) hn]
    calc |D.coef u| * (8 * S.cut j * S.norm * S.height s D f *
          mass (S.height s D) (C.erase (some f)) *
          ∏ B ∈ s.blocks.erase C, mass (S.height s D) B) =
        8 * S.cut j * S.norm * (|D.coef u| * (mass (S.height s D) C *
          ∏ B ∈ s.blocks.erase C, mass (S.height s D) B)) := by rw [h3]; ring
      _ ≤ S.pay j * (A * S.weight s) := mul_le_mul h4 h1 h2 (pay_pos hS j).le
      _ = _ := by ring
  · have e' : i ≠ g := fun e => hg (e ▸ hi)
    simpa only [mergeDress, Dress.set, update_of_ne e'] using V.keep i hi u
  · by_cases e : i = g
    · subst e
      simp only [mergeDress, Dress.set, update_self]
      rw [cutRead_same V hg u u', cutRead_same V hf u u']
    · simpa only [mergeDress, Dress.set, update_of_ne e] using V.same i hi u u'

theorem Valid.last (V : S.Valid H start A j 2 2 s D) (hS : S.Good) (hj : j ≤ S.last)
    (c : Close S.frame j s C f g) (hf : f ∉ H) (hg : g ∉ H) (hC : State.rest C f g = ∅) :
    S.Valid H start A j 2 2 (s.last j C) (S.lastDress j s D f g) := by
  have hn := one_pos.trans_le hS.norm
  have hC' : C = {some f, some g} := by
    rw [← insert_rest c.left c.right c.ne, hC, LawfulSingleton.insert_empty_eq]
  have hcf := one_pos.trans_le (hS.cut j)
  refine ⟨(Step.last c hC).family V.family, V.entry, ?_, fun u => ?_, V.keep, V.same,
    fun u u' => ?_⟩
  · refine le_trans ?_ V.total
    rw [sum_block _ c]
    exact Nat.le_add_left _ _
  · have h1 := V.budget u
    have h2 : 0 ≤ |D.coef u| * ∏ C ∈ s.blocks, mass (S.height s D) C :=
      mul_nonneg (abs_nonneg _) (prod_nonneg fun B _ => (mass_pos fun i _ => V.height_pos hS i).le)
    have tf := (V.entry f).trim_tame hS u
    have tg := (V.entry g).trim_tame hS u
    have hf0 := V.height_pos hS f
    have hg0 := V.height_pos hS g
    have h3 : |∫ ω, S.cutRead j s D f u ω * S.cutRead j s D g u ω ∂μ| ≤
        8 * S.cut j * (S.height s D f * S.height s D g) := by
      refine abs_integral_le_integral_abs.trans ?_
      refine ((((V.entry g).trim_moment hS u).mul_left tf tg ((V.entry f).trim_le hS u)).first
        (tf.mul tg) ?_).trans_eq ?_
      · exact mul_nonneg (mul_nonneg two_pos.le (mul_nonneg hcf.le hf0.le))
          (mul_nonneg two_pos.le hg0.le)
      · simp only [height]; ring
    have h4 : 8 * S.cut j ≤ S.pay j := by
      unfold pay; nlinarith [hS.cut j, hS.norm, mul_pos hcf hn, one_le_pow₀ hS.norm (n := 2)]
    have h5 : mass (S.height s D) C = S.height s D f * S.height s D g := by
      rw [hC', mass, prod_pair (by simpa using c.ne)]; rfl
    rw [prod_block _ c] at h1 h2
    have hr : 0 ≤ ∏ B ∈ s.blocks.erase C, mass (S.height s D) B :=
      prod_nonneg fun B _ => (mass_pos fun i _ => V.height_pos hS i).le
    change |D.coef u * _| * ∏ B ∈ s.blocks.erase C, mass (S.height s D) B ≤ _
    rw [abs_mul, State.last, weight_record hj]
    calc |D.coef u| * |∫ ω, S.cutRead j s D f u ω * S.cutRead j s D g u ω ∂μ| *
          ∏ B ∈ s.blocks.erase C, mass (S.height s D) B ≤
        |D.coef u| * (8 * S.cut j * (S.height s D f * S.height s D g)) *
          ∏ B ∈ s.blocks.erase C, mass (S.height s D) B := by gcongr
      _ = 8 * S.cut j * (|D.coef u| * (mass (S.height s D) C *
          ∏ B ∈ s.blocks.erase C, mass (S.height s D) B)) := by rw [h5]; ring
      _ ≤ S.pay j * (A * S.weight s) := mul_le_mul h4 h1 h2 (pay_pos hS j).le
      _ = _ := by ring
  · simp only [lastDress]
    rw [V.coef u u', cutRead_same V hg u u', cutRead_same V hf u u']

end Tower

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant
end
