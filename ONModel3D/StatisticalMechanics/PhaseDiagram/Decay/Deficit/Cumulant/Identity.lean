module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.State
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Tail
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Cumulant

/-! Joint cumulants of bounded functions: linearity in one slot and the merging identity,
lemma 3 of research/phase-diagram/work/deficit-merge.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant

open MeasureTheory Finset Function
open Table.Partition Table.Partition.Series

variable {Ω J : Type} [MeasurableSpace Ω] {μ : Measure Ω} [DecidableEq J]

/-- The joint cumulant in a probability space. -/
def cum (μ : Measure Ω) (G : J → Ω → ℝ) (C : Finset J) : ℝ :=
  Tensor.cumulant (fun F => ∫ ω, F ω ∂μ) G C

/-- The mixed moments. -/
def mixed (μ : Measure Ω) (G : J → Ω → ℝ) : Series J ℝ := moment (fun F => ∫ ω, F ω ∂μ) G

/-- The joint cumulants of all sets. -/
def cums (μ : Measure Ω) (G : J → Ω → ℝ) : Series J ℝ := cumul (fun F => ∫ ω, F ω ∂μ) G

omit [DecidableEq J] in
theorem mixed_apply (G : J → Ω → ℝ) (B : Finset J) : mixed μ G B = ∫ ω, ∏ i ∈ B, G i ω ∂μ := rfl

theorem cums_apply (G : J → Ω → ℝ) (B : Finset J) : cums μ G B = cum μ G B := rfl

omit [DecidableEq J] in
theorem mixed_congr {G G' : J → Ω → ℝ} {B : Finset J} (h : ∀ k ∈ B, G k = G' k) :
    mixed μ G B = mixed μ G' B := by
  simp only [mixed_apply]
  exact congrArg _ (funext fun ω => prod_congr rfl fun k hk => by rw [h k hk])

theorem cum_congr {G G' : J → Ω → ℝ} {C : Finset J} (h : ∀ k ∈ C, G k = G' k) :
    cum μ G C = cum μ G' C :=
  sum_congr rfl fun π _ => congrArg _ (prod_congr rfl fun _ hA =>
    mixed_congr (μ := μ) fun k hk => h k (π.subset hA hk))

theorem inver_congr {m m' : Series J ℝ} {B : Finset J} (h : ∀ S ⊆ B, m S = m' S) :
    inver m B = inver m' B :=
  sum_congr rfl fun π _ => congrArg _ (prod_congr rfl fun A hA => h A (π.subset hA))

/-- A cumulant is linear in every slot. -/
theorem cum_slot (G : J → Ω → ℝ) {C : Finset J} {k : J} (hk : k ∈ C) (F : Ω → ℝ) :
    cum μ (update G k F) C = ∑ S ∈ (C.erase k).powerset,
      (∫ ω, F ω * ∏ i ∈ S, G i ω ∂μ) * inver (mixed μ G) (C.erase k \ S) := by
  have hC := insert_erase hk
  have hn := notMem_erase k C
  have e : ∀ S ⊆ C.erase k, ∀ i ∈ S, update G k F i = G i := fun S hS i hi =>
    update_of_ne (fun h : i = k => hn (h ▸ hS hi)) _ _
  conv_lhs => rw [← hC]
  refine (slot_loga (mixed μ (update G k F)) hn).trans ?_
  rw [Series.mul_apply]
  refine sum_congr rfl fun S hS => ?_
  have hS := mem_powerset.1 hS
  rw [slot_apply _ fun h => hn (hS h)]
  congr 1
  · rw [mixed_apply]
    refine congrArg _ (funext fun ω => ?_)
    rw [prod_insert fun h => hn (hS h), update_self]
    exact congrArg _ (prod_congr rfl fun i hi => by rw [e S hS i hi])
  · exact inver_congr fun T hT => mixed_congr (e T (hT.trans sdiff_subset))

variable [IsProbabilityMeasure μ]

theorem cum_update_sub {G : J → Ω → ℝ} (hG : ∀ k, Tame (G k)) {C : Finset J} {k : J} (hk : k ∈ C)
    {F F' : Ω → ℝ} (hF : Tame F) (hF' : Tame F') :
    cum μ (update G k F) C - cum μ (update G k F') C =
      cum μ (update G k fun ω => F ω - F' ω) C := by
  simp only [cum_slot G hk]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun S _ => ?_
  have hP : Tame fun ω => ∏ i ∈ S, G i ω := Tame.prod S fun i _ => hG i
  rw [← sub_mul, ← integral_sub (hF.mul hP).integrable (hF'.mul hP).integrable]
  simp only [sub_mul]

theorem mean_one : (fun F : Ω → ℝ => ∫ ω, F ω ∂μ) (fun _ => 1) = 1 := by simp

theorem expo_cums (G : J → Ω → ℝ) : expo (cums μ G) = mixed μ G := expo_cumulant mean_one G

omit [DecidableEq J] in
theorem mixed_empty (G : J → Ω → ℝ) : mixed μ G ∅ = 1 := by simp [mixed_apply]

theorem mixed_insert (G : J → Ω → ℝ) {a : J} {B : Finset J} (h : a ∉ B) :
    mixed μ G (insert a B) = (slot a (cums μ G) * mixed μ G) B := by
  rw [← expo_cums, expo_insert _ h]

theorem cum_single (G : J → Ω → ℝ) (a : J) : cum μ G {a} = ∫ ω, G a ω ∂μ := by
  have h := mixed_insert (μ := μ) G (notMem_empty a)
  rw [Series.mul_empty, mixed_empty, mul_one, slot_apply _ (notMem_empty a), cums_apply] at h
  rw [← insert_empty_eq a, ← h, mixed_apply]
  simp

/-- Two derivatives of the moments. -/
theorem mixed_insert_two (G : J → Ω → ℝ) {a b : J} {S : Finset J} (ha : a ∉ insert b S)
    (hb : b ∉ S) : mixed μ G (insert a (insert b S)) =
      ((slot b (slot a (cums μ G)) + slot a (cums μ G) * slot b (cums μ G)) * mixed μ G) S := by
  rw [mixed_insert G ha, mul_insert _ _ hb, add_mul, mul_assoc, Series.add_apply, Series.add_apply]
  congr 1
  refine Series.mul_congr (fun _ _ => rfl) fun T hT => ?_
  have hT' : b ∉ T := fun h => hb (hT h)
  rw [slot_apply _ hT', mixed_insert G hT']

theorem cum_pair {G : J → Ω → ℝ} {a b : J} (h : a ≠ b) (ha : ∫ ω, G a ω ∂μ = 0) :
    cum μ G {a, b} = ∫ ω, G a ω * G b ω ∂μ := by
  have hn : a ∉ insert b (∅ : Finset J) := by simpa using h
  have e := mixed_insert_two (μ := μ) G hn (notMem_empty b)
  rw [Series.mul_empty, mixed_empty, mul_one, Series.add_apply, Series.mul_empty, slot_apply _ (notMem_empty b),
    slot_apply _ hn, slot_apply _ (notMem_empty a), cums_apply, cums_apply, insert_empty_eq a,
    cum_single, ha, zero_mul, add_zero, mixed_apply] at e
  rw [← insert_empty_eq b, ← e]
  simp [prod_pair h]

theorem cum_merge_aux {G : J → Ω → ℝ} (hG : ∀ k, Tame (G k)) {a b : J} {S : Finset J}
    (ha : a ∉ insert b S) (hb : b ∉ S) (hS : S ≠ ∅) (ha0 : ∫ ω, G a ω ∂μ = 0)
    (hb0 : ∫ ω, G b ω ∂μ = 0) : cum μ G (insert a (insert b S)) =
      cum μ (update G b (centre μ fun ω => G a ω * G b ω)) (insert b S) -
        ∑ U ∈ (S.powerset.erase ∅).erase S, cum μ G (insert a U) * cum μ G (insert b (S \ U)) := by
  set P := centre μ fun ω => G a ω * G b ω with hP
  set G' := update G b P with hG'
  let c := ∫ ω, G a ω * G b ω ∂μ
  let δ : Series J ℝ := fun B => if B = ∅ then c else 0
  let X := slot b (slot a (cums μ G)) + slot a (cums μ G) * slot b (cums μ G)
  have same (T : Finset J) (hT : T ⊆ S) : mixed μ G' T = mixed μ G T :=
    mixed_congr fun k hk => update_of_ne (fun h : k = b => hb (h ▸ hT hk)) _ _
  have δmul (T : Finset J) : (δ * mixed μ G) T = c * mixed μ G T := by
    rw [Series.mul_apply, sum_eq_single_of_mem ∅ (empty_mem_powerset T) fun U _ hU => by
      simp [δ, hU]]
    simp [δ]
  have key : ∀ T ⊆ S, (slot b (cums μ G') * mixed μ G) T = ((X - δ) * mixed μ G) T := by
    intro T hT
    have hbT : b ∉ T := fun h => hb (hT h)
    have haT : a ∉ insert b T := fun h => ha (insert_subset_insert b hT h)
    have e1 : (slot b (cums μ G') * mixed μ G) T = mixed μ G' (insert b T) := by
      rw [mixed_insert G' hbT]
      exact Series.mul_congr (fun _ _ => rfl) fun U hU => (same U (hU.trans hT)).symm
    have hT' : Tame fun ω => ∏ i ∈ T, G i ω := Tame.prod T fun i _ => hG i
    rw [e1, sub_mul, Series.sub_apply, δmul, ← mixed_insert_two G haT hbT, mixed_apply,
      mixed_apply, mixed_apply, ← integral_const_mul,
      ← integral_sub (Tame.prod _ fun i _ => hG i).integrable ((Tame.const c).mul hT').integrable]
    refine congrArg _ (funext fun ω => ?_)
    rw [prod_insert hbT, prod_insert haT, prod_insert hbT, hG', update_self,
      prod_congr rfl fun i hi => by rw [update_of_ne (fun h : i = b => hbT (h ▸ hi))]]
    simp only [hP, centre, c]
    ring
  have inv : mixed μ G * expo (-cums μ G) = 1 := by rw [← expo_cums, mul_comm, expo_neg_mul]
  have e := Series.mul_congr (G := expo (-cums μ G)) key fun _ _ => rfl
  rw [mul_assoc, mul_assoc, inv, mul_one, mul_one, slot_apply _ hb, Series.sub_apply] at e
  simp only [δ, hS, ite_false, sub_zero, X, Series.add_apply] at e
  rw [slot_apply _ hb, slot_apply _ ha, Series.mul_apply, cums_apply, cums_apply] at e
  rw [e, eq_sub_iff_add_eq, add_right_inj]
  have haS : a ∉ S := fun h => ha (mem_insert_of_mem h)
  have hmem : S ∈ S.powerset.erase ∅ := mem_erase.2 ⟨hS, mem_powerset_self S⟩
  rw [← add_sum_erase _ _ (empty_mem_powerset S), ← add_sum_erase _ _ hmem,
    slot_apply _ (notMem_empty a), Finset.sdiff_self, slot_apply _ (notMem_empty b), cums_apply,
    cums_apply, insert_empty_eq a, insert_empty_eq b, cum_single, cum_single, ha0, hb0, zero_mul,
    mul_zero, zero_add, zero_add]
  refine sum_congr rfl fun U hU => ?_
  have hU := mem_powerset.1 (mem_erase.1 (mem_erase.1 hU).2).2
  rw [slot_apply _ fun h => haS (hU h), slot_apply _ fun h => hb (sdiff_subset h)]
  rfl

variable {ι : Type} [DecidableEq ι]

/-- Lemma 3.2: two slots of a cumulant are merged, and the proper splittings are taken off. -/
theorem cum_merge {G : Option ι → Ω → ℝ} (hG : ∀ k, Tame (G k)) {C : Finset (Option ι)} {f g : ι}
    (hf : some f ∈ C) (hg : some g ∈ C) (h : f ≠ g) (hJ : State.rest C f g ≠ ∅)
    (hf0 : ∫ ω, G (some f) ω ∂μ = 0) (hg0 : ∫ ω, G (some g) ω ∂μ = 0) : cum μ G C =
      cum μ (update G (some g) (centre μ fun ω => G (some f) ω * G (some g) ω)) (C.erase (some f)) -
        ∑ U ∈ State.parts C f g, cum μ G (insert (some f) U) *
          cum μ G (insert (some g) (State.rest C f g \ U)) := by
  have hb : some g ∉ State.rest C f g := fun k => (mem_rest.1 k).1 rfl
  have hC := insert_rest hf hg h
  have ha : some f ∉ insert (some g) (State.rest C f g) := by
    simp [State.rest, h]
  have he : C.erase (some f) = insert (some g) (State.rest C f g) := by
    conv_lhs => rw [← hC, erase_insert ha]
  have := cum_merge_aux hG ha hb hJ hf0 hg0
  rw [hC] at this
  rw [this, he]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant
end
