module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Double
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Quadrant

/-!
# Folding at the two opposite layers of a cylinder

The coordinates are kept on the original index set. Each fixed vertex
still carries just one angle. In each pair the vertex with smaller
representative stores the mean and the other stores the difference.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period.Sign

open MeasureTheory StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open StatisticalMechanics.FixedCenter.Large.Plane
open scoped Topology

variable {B H : Type} {L : ℕ} [NeZero L]

def mean (σ : SpinTable L B) (t : Time L) (z : B) : Circle :=
  if t.val < (-t).val then σ (t,z) else σ (-t,z)

def phase (σ : SpinTable L B) (t : Time L) (z : B) : Circle :=
  if t.val < (-t).val then σ (-t,z)
  else if (-t).val < t.val then (σ (t,z))⁻¹ else 1

theorem same {t : Time L} (h : t.val = (-t).val) : t = -t :=
  ZMod.val_injective _ h

theorem mean_neg (σ : SpinTable L B) (t : Time L) (z : B) :
    mean σ (-t) z = mean σ t z := by
  simp only [mean, neg_neg]
  rcases lt_trichotomy t.val (-t).val with h | h | h
  · rw [ite_eq_right h.not_gt, ite_eq_left h]
  · rw [ite_eq_right (not_lt.mpr h.le), ite_eq_right (not_lt.mpr h.ge)]
    exact congrArg (fun s => σ (s,z)) (same h)
  · rw [ite_eq_left h, ite_eq_right h.not_gt]

omit [NeZero L] in
theorem phase_neg (σ : SpinTable L B) (t : Time L) (z : B) :
    phase σ (-t) z = (phase σ t z)⁻¹ := by
  simp only [phase, neg_neg]
  rcases lt_trichotomy t.val (-t).val with h | h | h
  · simp [h,h.not_gt]
  · simp [h]
  · simp [h,h.not_gt]

def fold (L : ℕ) [NeZero L] (B : Type) : SpinTable L B →* SpinTable L B where
  toFun σ p := mean σ p.1 p.2 * phase σ p.1 p.2
  map_one' := by
    funext ⟨t,z⟩
    simp [mean,phase]
  map_mul' := by
    intro σ τ
    funext ⟨t,z⟩
    simp only [mean, phase, Pi.mul_apply]
    split_ifs <;> (try simp only [mul_inv_rev, mul_one]) <;> ac_rfl

theorem fold_eq (σ : SpinTable L B) (t : Time L) (z : B) :
    fold L B σ (t,z) = mean σ t z * phase σ t z := rfl

theorem fold_neg (σ : SpinTable L B) (t : Time L) (z : B) :
    fold L B σ (-t,z) = mean σ t z / phase σ t z := by
  rw [fold_eq,mean_neg,phase_neg,div_eq_mul_inv]

theorem fold_fixed (σ : SpinTable L B) {t : Time L} (ht : t = -t) (z : B) :
    fold L B σ (t,z) = σ (t,z) := by
  simp [fold_eq,mean,phase,← ht]

theorem fold_continuous : Continuous (fold L B) := by
  refine continuous_pi fun ⟨t,z⟩ => ?_
  simp only [fold_eq,mean,phase]
  split_ifs <;> fun_prop

theorem fold_surjective : Function.Surjective (fold L B) := by
  intro τ
  choose a ha using fun t z => XY.exists_square_root (τ (t,z) / τ (-t,z))
  let σ : SpinTable L B := fun ⟨t,z⟩ =>
    if t.val < (-t).val then τ (-t,z) * a t z
    else if (-t).val < t.val then a (-t) z else τ (t,z)
  refine ⟨σ, ?_⟩
  funext ⟨t,z⟩
  rcases lt_trichotomy t.val (-t).val with h | h | h
  · simp only [fold_eq,mean,phase,σ,neg_neg,ite_eq_left h,ite_eq_right h.not_gt]
    rw [mul_assoc, ha, mul_div_cancel]
  · rw [fold_fixed _ (same h)]
    simp [σ,h]
  · simp only [fold_eq,mean,phase,σ,neg_neg,ite_eq_left h,ite_eq_right h.not_gt]
    rw [mul_inv_cancel_right]

theorem fold_preserving [Fintype B] :
    MeasurePreserving (fold L B) (XY.product _) (XY.product _) :=
  MonoidHom.measurePreserving fold_continuous fold_surjective rfl

def SameSide (t s : Time L) : Prop :=
  (t.val ≤ (-t).val ∧ s.val ≤ (-s).val) ∨
  ((-t).val ≤ t.val ∧ (-s).val ≤ s.val)

omit [NeZero L] in
theorem sameSide_self (t : Time L) : SameSide t t := by
  simpa only [SameSide, and_self] using le_total t.val (-t).val

theorem sameSide_next (t : Time L) : SameSide t (t+1) := by
  unfold SameSide
  by_cases ht : t = 0
  · rw [ht,neg_zero]
    omega
  by_cases hs : t+1 = 0
  · rw [hs,neg_zero]
    omega
  let : NeZero t := ⟨ht⟩
  let : NeZero (t+1) := ⟨hs⟩
  rw [ZMod.val_neg_of_ne_zero t,ZMod.val_neg_of_ne_zero (t+1)]
  have hL := NeZero.ne L
  have h₁ := ZMod.val_one'' (by omega : 2*L ≠ 1)
  by_cases h : t.val + (1 : Time L).val < 2*L
  · rw [ZMod.val_add_of_lt h]
    omega
  have hh := ZMod.val_add_val_of_le (not_lt.mp h)
  have hx := ZMod.val_lt t
  exact (hs (ZMod.val_injective _ (by rw [ZMod.val_zero]; omega))).elim

omit [NeZero L] in
theorem middle : (L : Time L) = -(L : Time L) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]

theorem left (hL : 2 ≤ L) : (1 : Time L).val < (-(1 : Time L)).val := by
  have h₁ := ZMod.val_one'' (by omega : 2*L ≠ 1)
  let : NeZero (1 : Time L) := ⟨fun h => by rw [h,ZMod.val_zero] at h₁; omega⟩
  rw [ZMod.val_neg_of_ne_zero]
  omega

theorem right (hL : 2 ≤ L) : ((L : Time L) - 1).val < (-((L : Time L) - 1)).val := by
  have h₁ := ZMod.val_one'' (by omega : 2*L ≠ 1)
  have h₂ := ZMod.val_natCast_of_lt (by omega : L < 2*L)
  have h₃ := ZMod.val_sub (by omega : (1 : Time L).val ≤ (L : Time L).val)
  let : NeZero ((L : Time L)-1) :=
    ⟨fun h => by rw [h,ZMod.val_zero] at h₃; omega⟩
  rw [ZMod.val_neg_of_ne_zero]
  omega

/-! ## The folded Boltzmann factor -/

variable [Fintype B]

def Good (F : SpinTable L B → ℝ) : Prop :=
  ∃ f : C(SpinTable L B, ℝ), f ∈ quadrant _ ∧ ∀ σ, f σ = F σ

namespace Good

variable {F G : SpinTable L B → ℝ}

theorem congr (hf : Good F) (h : ∀ σ, F σ = G σ) : Good G :=
  (funext h : F = G) ▸ hf

theorem const {a : ℝ} (ha : 0 ≤ a) : Good (fun _ : SpinTable L B => a) :=
  ⟨_,quadrant_const ha, fun _ => rfl⟩

theorem add (hf : Good F) (hg : Good G) : Good (fun σ => F σ + G σ) := by
  obtain ⟨f,hf,ef⟩ := hf
  obtain ⟨g,hg,eg⟩ := hg
  exact ⟨_,add_mem hf hg,fun σ => congrArg₂ (· + ·) (ef σ) (eg σ)⟩

theorem mul (hf : Good F) (hg : Good G) : Good (fun σ => F σ * G σ) := by
  obtain ⟨f,hf,ef⟩ := hf
  obtain ⟨g,hg,eg⟩ := hg
  exact ⟨_,mul_mem hf hg,fun σ => congrArg₂ (· * ·) (ef σ) (eg σ)⟩

theorem exp (hf : Good F) : Good (fun σ => Real.exp (F σ)) := by
  obtain ⟨f,hf,ef⟩ := hf
  exact ⟨_,quadrant_exp hf,fun σ => congrArg Real.exp (ef σ)⟩

theorem sum {E : Type} [Fintype E] {f : E → SpinTable L B → ℝ}
    (hf : ∀ e, Good (f e)) : Good (fun σ => ∑ e, f e σ) := by
  choose g hg he using hf
  refine ⟨∑ e, g e, sum_mem fun e _ => hg e, ?_⟩
  intro σ
  simp only [ContinuousMap.sum_apply, he]

theorem nonneg (hf : Good F) : 0 ≤ ∫ σ, F σ ∂XY.product _ := by
  obtain ⟨f,hf,ef⟩ := hf
  rw [← show (fun σ => f σ) = F from funext ef]
  exact quadrant_integral_nonneg hf

end Good

def Positive (f : SpinTable L B → Circle) : Prop :=
  Good (fun σ => XY.re (f σ)) ∧ Good (fun σ => XY.im (f σ))

theorem coordinate (p : Vertex L B) : Positive (fun σ => σ p) :=
  ⟨⟨_,quadrant_cosine p,fun _ => rfl⟩, ⟨_,quadrant_sine p,fun _ => rfl⟩⟩

theorem positive_one : Positive (fun _ : SpinTable L B => 1) :=
  ⟨Good.const (by simp [XY.re]), Good.const (by simp [XY.im])⟩

theorem Positive.dot {f g : SpinTable L B → Circle} (hf : Positive f) (hg : Positive g) :
    Good (fun σ => XY.re (f σ / g σ)) :=
  ((hf.1.mul hg.1).add (hf.2.mul hg.2)).congr fun _ => (XY.real_div _ _).symm

theorem mean_positive (t : Time L) (z : B) : Positive (fun σ => mean σ t z) := by
  by_cases h : t.val < (-t).val
  · simp only [mean,ite_eq_left h]
    exact coordinate _
  simp only [mean,ite_eq_right h]
  exact coordinate _

theorem phase_positive {t : Time L} (h : t.val ≤ (-t).val) (z : B) :
    Positive (fun σ => phase σ t z) := by
  rcases h.eq_or_lt with h | h
  · simp only [phase,h,lt_self_iff_false,ite_false]
    exact positive_one
  simp only [phase,ite_eq_left h]
  exact coordinate _

theorem phase_dot {t s : Time L} (h : SameSide t s) (z w : B) :
    Good (fun σ => XY.re (phase σ t z / phase σ s w)) := by
  rcases h with h | h
  · exact (phase_positive h.1 z).dot (phase_positive h.2 w)
  have ht : (-t).val ≤ (- -t).val := by rw [neg_neg]; exact h.1
  have hs : (-s).val ≤ (- -s).val := by rw [neg_neg]; exact h.2
  refine ((phase_positive hs w).dot (phase_positive ht z)).congr fun σ => ?_
  rw [phase_neg,phase_neg,inv_div_inv]

omit [Fintype B] in
theorem reflected_dot (σ : SpinTable L B) (t s : Time L) (z w : B) :
    XY.re (fold L B σ (t,z) / fold L B σ (s,w)) +
        XY.re (fold L B σ (-t,z) / fold L B σ (-s,w)) =
      2 * XY.re (mean σ t z / mean σ s w) * XY.re (phase σ t z / phase σ s w) := by
  rw [fold_neg,fold_neg,fold_eq,fold_eq,mul_div_mul_comm,div_div_div_comm,
    XY.real_mul,XY.real_div (mean _ _ _ / _) (phase _ _ _ / _)]
  ring

def reverse : Edge L B H → Edge L B H
  | (t,.inl z) => (-(t+1),.inl z)
  | (t,.inr h) => (-t,.inr h)

def rev : Equiv.Perm (Edge L B H) :=
  Function.Involutive.toPerm reverse (by
    rintro ⟨t,z | h⟩
    · simp only [reverse,show -(t+1)+1 = -t by abel,neg_neg]
    · simp [reverse])

def interaction (u v : H → B) (e : Edge L B H) (σ : SpinTable L B) : ℝ :=
  XY.re (σ (start u e) / σ (stop v e))

theorem flip_dot (a b : Circle) : XY.re (a/b) = XY.re (b/a) := by
  rw [XY.real_div, XY.real_div b]
  ring

theorem interaction_pair (u v : H → B) (e : Edge L B H) :
    Good (fun σ => interaction u v e (fold L B σ) + interaction u v (rev e) (fold L B σ)) := by
  rcases e with ⟨t,z|h⟩

  · refine (((Good.const (by norm_num : (0:ℝ) ≤ 2)).mul
      ((mean_positive t z).dot (mean_positive (t+1) z))).mul
      (phase_dot (sameSide_next t) z z)).congr fun σ => ?_
    change _ = XY.re (fold L B σ (t,z) / fold L B σ (t+1,z)) +
      XY.re (fold L B σ (-(t+1),z) / fold L B σ (-(t+1)+1,z))
    rw [show -(t+1)+1 = -t by abel, flip_dot (fold _ _ _ (-(t+1),_))]
    exact (reflected_dot σ t (t+1) z z).symm
  · refine (((Good.const (by norm_num : (0:ℝ) ≤ 2)).mul
      ((mean_positive t (u h)).dot (mean_positive t (v h)))).mul
      (phase_dot (sameSide_self t) (u h) (v h))).congr fun σ => ?_
    exact (reflected_dot σ t t (u h) (v h)).symm

theorem weight_good [Fintype H] (u v : H → B) {β : ℝ} (hb : 0 ≤ β) :
    Good (fun σ => weight L u v β (fold L B σ)) := by
  have hp := Good.sum (fun e : Edge L B H =>
    (Good.const (by positivity : 0 ≤ β / 2)).mul (interaction_pair u v e))
  refine hp.exp.congr fun σ => congrArg Real.exp ?_
  change _ = ∑ e, β * interaction u v e (fold L B σ)
  rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_add_distrib]
  rw [Equiv.sum_comp rev (fun e => interaction u v e (fold L B σ))]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period.Sign
end
