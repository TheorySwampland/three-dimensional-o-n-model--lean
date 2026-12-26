module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Matrix.Part
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Domain

/-! Coordinate restrictions on each slot. The domain of all indices is fixed while
the retained sets can change from one slot to the next. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset Table.Partition

variable {J V : Type} [Fintype J] [DecidableEq J] [DecidableEq V]
  {D U : Finset V} {S : J → Finset V} {p c : ℝ}

def clip (D : Finset V) (S : J → Finset V) (F : (J → V) → ℝ) (x : J → ↥D) : ℝ :=
  if ∀ a, (x a).val ∈ S a then F (fun a => (x a).val) else 0

def pick (D T : Finset V) (x : ↥D) : ℝ := if x.val ∈ T then 1 else 0

omit [DecidableEq J] in
theorem prod_pick (D : Finset V) (S : J → Finset V) (x : J → ↥D) :
    ∏ a, pick D (S a) (x a) = if ∀ a, (x a).val ∈ S a then 1 else 0 := by
  split_ifs with h
  · exact prod_eq_one fun a _ => ite_eq_left (h a)
  · push Not at h
    obtain ⟨a,ha⟩ := h
    exact prod_eq_zero (mem_univ a) (ite_eq_right ha)

theorem clip_act (D : Finset V) (S : J → Finset V) (F : (J → V) → ℝ) :
    clip D S F = act (fun a => diag (pick D (S a)))
      (fun x : J → ↥D => F fun a => (x a).val) := by
  funext x
  rw [act_diag,prod_pick,clip]; split_ifs <;> simp

theorem clip_size (hs : ∀ a, S a ⊆ D) (F : (J → V) → ℝ) :
    size (clip D S F) = rect S F := by
  unfold size rect clip
  simp only [ite_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,← sum_filter]
  refine congrArg Real.sqrt (sum_bij' (fun x _ a => (x a).val)
    (fun x hx a => ⟨x a,hs a (Fintype.mem_piFinset.mp hx a)⟩) ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))
  · exact fun x hx => Fintype.mem_piFinset.mpr (mem_filter.mp hx).2
  · exact fun x hx => mem_filter.mpr ⟨mem_univ _,Fintype.mem_piFinset.mp hx⟩

omit [DecidableEq J] in
theorem clip_sum (F G : (J → V) → ℝ) : clip D S (fun x => F x + G x) =
    fun x => clip D S F x + clip D S G x := by
  ext x
  unfold clip
  split_ifs <;> simp

omit [DecidableEq J] in
theorem clip_sub (F G : (J → V) → ℝ) : clip D S (fun x => F x - G x) =
    fun x => clip D S F x - clip D S G x := by
  ext x
  unfold clip
  split_ifs <;> simp


/-- The retained slots may first be injected into a different ambient type,
where one knows a bound on the unrestricted table. -/
theorem Cross.move (hp : 1 < p) (s : J → Prop) [DecidablePred s]
    (φ : V → V) (hφ : Function.Injective φ) (hs : ∀ a, ∀ x ∈ S a, φ x ∈ U)
    {F G : (J → V) → ℝ} (he : ∀ x, F x = G (φ ∘ x))
    (h : Cross p (bend s (fun x : J → ↥U => G fun a => (x a).val)) c) :
    Cross p (bend s (clip D S F)) c := by
  let D₁ (x : {j // s j} → ↥D) := ∀ j, (x j).val ∈ S j.val
  let D₂ (y : {j // ¬s j} → ↥D) := ∀ j, (y j).val ∈ S j.val
  let f (x : {x // D₁ x}) (a : {j // s j}) : ↥U := ⟨φ (x.val a).val,hs _ _ (x.property a)⟩
  let g (y : {y // D₂ y}) (a : {j // ¬s j}) : ↥U := ⟨φ (y.val a).val,hs _ _ (y.property a)⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (funext fun a =>
    Subtype.ext (hφ (congrArg Subtype.val (congrFun h a))))
  have hg : Function.Injective g := fun _ _ h => Subtype.ext (funext fun a =>
    Subtype.ext (hφ (congrArg Subtype.val (congrFun h a))))
  classical
  apply Cross.support hp D₁ D₂
  · intro x y hxy
    refine ite_eq_right fun h₁ => hxy ⟨fun a => ?_,fun a => ?_⟩
    · simpa only [dite_eq_left a.property] using h₁ a.val
    · simpa only [dite_eq_right a.property] using h₁ a.val
  · refine Eq.mp (congrArg (fun M => Schatten.norm p (Matrix.of M) ≤ c) ?_) (h.part hp hf hg)
    funext x y
    rw [bend,bend,clip,ite_eq_left,he]
    · refine congrArg G (funext fun a => ?_)
      by_cases ha : s a
      · simp only [ha,dite_true,Function.comp_apply]; rfl
      · simp only [ha,dite_false,Function.comp_apply]; rfl
    · intro a
      by_cases ha : s a
      · rw [dite_eq_left ha]; exact x.property ⟨a,ha⟩
      · rw [dite_eq_right ha]; exact y.property ⟨a,ha⟩


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
