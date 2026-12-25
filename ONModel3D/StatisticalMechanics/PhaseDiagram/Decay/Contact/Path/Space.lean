module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path.Cut
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-! The chains as commuting endomorphisms of the space of bounded functions of the
tables, and the multiplication by the time `1 - q x`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.NonGaussian

variable {I E : Type}

theorem clip_clip (q : I → ℝ) : clip (clip q) = clip q := clip_eq (clip_inside q)

/-- Bounded measurable functions of the clipped table. -/
def Table (I : Type) : Submodule ℂ ((I → ℝ) → ℂ) where
  carrier := {F | Good F ∧ ∀ q, F (clip q) = F q}
  add_mem' hf hh := ⟨hf.1.add hh.1, fun q => congrArg₂ (· + ·) (hf.2 q) (hh.2 q)⟩
  zero_mem' := ⟨Good.zero, fun _ => rfl⟩
  smul_mem' c _ hf := ⟨hf.1.smul c, fun q => congrArg (c * ·) (hf.2 q)⟩

theorem tgood (F : Table I) : Good F.val := F.property.1

theorem tclip (F : Table I) (q : I → ℝ) : F.val (Path.clip q) = F.val q := F.property.2 q

/-- Two tables agree when they agree on the admissible tables. -/
theorem ext_inside {F G : Table I} (h : ∀ q, Inside q → F.val q = G.val q) : F = G :=
  Subtype.ext (funext fun q => by rw [← tclip F, ← tclip G]; exact h _ (clip_inside q))

/-- The table of a good function. -/
def tab (F : (I → ℝ) → ℂ) (hF : Good F) : Table I :=
  ⟨fun q => F (Path.clip q), ⟨hF.measurable.comp measurable_clip, hF.bound.imp fun _ h q _ =>
    h _ (clip_inside q)⟩, fun q => congrArg F (clip_clip q)⟩

theorem tab_apply {F : (I → ℝ) → ℂ} (hF : Good F) {q : I → ℝ} (hq : Inside q) :
    (tab F hF).val q = F q := congrArg F (clip_eq hq)

/-- The time at `x`, one minus the squared radius left. -/
def time (x : I) : Module.End ℂ (Table I) where
  toFun F := ⟨fun q => (1 - (Path.clip q x : ℂ)) * F.val q, by
    obtain ⟨M, hM⟩ := (tgood F).bound
    refine ⟨⟨(measurable_const.sub (Complex.measurable_ofReal.comp
      ((measurable_pi_apply x).comp measurable_clip))).mul (tgood F).measurable, M, fun q hq => ?_⟩,
      fun q => by beta_reduce; rw [clip_clip, tclip F]⟩
    have h := clip_inside q
    have he : ‖(1 - (Path.clip q x : ℂ))‖ ≤ 1 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr (show Path.clip q x ≤ 1 from h.2 x))]
      exact sub_le_self _ (h.1 x)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) he).trans (hM q hq)⟩
  map_add' F G := Subtype.ext (funext fun q => mul_add _ _ _)
  map_smul' c F := Subtype.ext (funext fun q => mul_left_comm _ _ _)

theorem time_apply (x : I) (F : Table I) {q : I → ℝ} (hq : Inside q) :
    (time x F).val q = F.val q - scale x F.val q := by
  change (1 - (Path.clip q x : ℂ)) * F.val q = F.val q - (q x : ℂ) * F.val q
  rw [clip_eq hq]
  ring

theorem time_one (x : I) (F : Table I) : (time x F).val 1 = 0 := by
  rw [time_apply x F ⟨zero_le_one, le_rfl⟩]
  simp [scale]

variable [Fintype I] [Fintype E] [DecidableEq I] (g : Bridge.Graph I E)

omit [Fintype I] in
theorem trace_clip (a b : I) (q : I → ℝ) : trace g a b (clip q) = trace g a b q := by
  rw [trace, trace, clip_clip]

/-- The chains from `a` to `b`. -/
def ch (a b : I) : Module.End ℂ (Table I) where
  toFun F := ⟨carry g a b F.val, (tgood F).carry g a b, fun q => by rw [carry, carry, trace_clip]⟩
  map_add' F G := Subtype.ext (funext fun q => carry_add g a b (tgood F) (tgood G) q)
  map_smul' c F := Subtype.ext (funext fun q => carry_smul g a b c F.val q)

theorem ch_apply (a b : I) (F : Table I) (q : I → ℝ) : (ch g a b F).val q = carry g a b F.val q := rfl

theorem ch_comm (a b c d : I) : Commute (ch g a b) (ch g c d) :=
  LinearMap.ext fun F => ext_inside fun _ hq => carry_comm g a b c d (tgood F) hq

theorem ch_time (x a b : I) : ch g a b * time x = time x * ch g a b + ch g a x * ch g x b := by
  refine LinearMap.ext fun F => ext_inside fun q hq => ?_
  have h1 : (ch g a b (time x F)).val q =
      carry g a b F.val q + (-1) * carry g a b (scale x F.val) q := by
    rw [ch_apply, carry_congr g a b (h := fun r => F.val r + (-1) * scale x F.val r)
      (fun r hr => by rw [time_apply x F hr]; ring) q,
      carry_add g a b (tgood F) (((tgood F).scale x).smul _), carry_smul]
  have h2 := carry_scale g x a b (tgood F) hq
  change (ch g a b (time x F)).val q = (time x (ch g a b F)).val q +
    carry g a x (carry g x b F.val) q
  rw [h1, time_apply x _ hq]
  change _ = carry g a b F.val q - scale x (carry g a b F.val) q + _
  rw [h2]
  ring

omit [Fintype I] in
theorem jump_symm (a b : I) : g.jump a b = g.jump b a := by
  unfold Bridge.Graph.jump
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_bool, Fintype.sum_bool, add_comm]
  simp only [Bridge.Graph.tail, Bridge.Graph.head, XY.Current.rate, Bool.false_eq_true, ite_true,
    ite_false, and_comm]

private theorem last_step (a b : I) {f : (I → ℝ) → ℂ} (hf : Good f) {q : I → ℝ} (hq : Inside q) :
    carry g b a f q = (if a = b then rest a f q else 0) +
      ∑ c, (g.jump a c : ℂ) * rest a (carry g b c f) q := by
  let G (b : I) (q : I → ℝ) : ℂ := (if b = a then rest a f else fun _ => 0) q +
    ∑ c, (g.jump c a : ℂ) * carry g b c (rest a f) q
  have hr := hf.rest a
  have hG (b : I) : Good (G b) := (hr.ite _).add (Good.sum _ fun c => (hr.carry g b c).smul _)
  have h := solve g (F := G) (T := fun b => if b = a then f else fun _ => 0) hG
    (fun b => hf.ite _) (fun b q hq => ?_) b hq
  · simp only [carry_ite, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    rw [← h]
    simp only [G]
    congr 1
    · by_cases hab : a = b
      · subst hab; simp
      · simp [hab, Ne.symm hab]
    · exact Finset.sum_congr rfl fun c _ => by rw [jump_symm g c a, rest_carry g a b c hf hq]
  · rw [rest_ite]
    have hl (d : I) : rest b (G d) q = (if d = a then rest b (rest a f) q else 0) +
        ∑ c, (g.jump c a : ℂ) * rest b (carry g d c (rest a f)) q := by
      simp only [G]
      rw [rest_add b (hr.ite _) (Good.sum _ fun c => (hr.carry g d c).smul _), rest_ite]
      refine congrArg _ ((carry_sum _ _ b b (fun c => (hr.carry g d c).smul _) q).trans ?_)
      exact Finset.sum_congr rfl fun c _ => rest_smul b _ _ q
    simp only [hl, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    have hc (c : I) := carry_step g b c hq hr
    simp only [G, hc, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    have hsw : ∑ x, (g.jump x a : ℂ) * ∑ c, (g.jump b c : ℂ) * rest b (carry g c x (rest a f)) q =
        ∑ d, (g.jump b d : ℂ) * ∑ c, (g.jump c a : ℂ) * rest b (carry g d c (rest a f)) q := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => by ring
    rw [hsw]
    by_cases hb : b = a
    · subst hb; simp only [ite_true]
    · simp only [ite_eq_right hb]

/-- A chain may be read in both directions. -/
theorem carry_symm (a b : I) {f : (I → ℝ) → ℂ} (hf : Good f) {q : I → ℝ} (hq : Inside q) :
    carry g b a f q = carry g a b f q := by
  rw [solve g (F := fun a => carry g b a f) (T := fun a => if a = b then f else fun _ => 0)
    (fun a => hf.carry g b a) (fun a => hf.ite _) (fun a q hq => ?_) a hq]
  · simp only [carry_ite, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · rw [last_step g a b hf hq, rest_ite]

theorem ch_symm (a b : I) : ch g b a = ch g a b :=
  LinearMap.ext fun F => ext_inside fun _ hq => carry_symm g a b (tgood F) hq

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path
end
