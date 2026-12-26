module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Transform.Action

/-! Transfer of an operator bound between a single slot and a bipartition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Finset Table.Partition

variable {α β J V W : Type} [Fintype α] [Fintype β]
    [DecidableEq J] [Fintype V] [Fintype W] {c d : ℝ}

theorem bound_sub {F G : α → β → ℝ} (hF : Bound F c) (hG : Bound G d) :
    Bound (fun x y => F x y - G x y) (c+d) := by
  refine ⟨add_nonneg hF.1 hG.1, fun u v => ?_⟩
  simp only [sub_mul, sum_sub_distrib, add_mul]
  exact (abs_sub _ _).trans (add_le_add (hF.2 u v) (hG.2 u v))

theorem bound_abs {F : α → β → ℝ} (h : Bound (fun x y => |F x y|) c) : Bound F c := by
  refine ⟨h.1, fun u v => ?_⟩
  have hh := h.2 (fun x => |u x|) (fun y => |v y|)
  simp only [size, sq_abs] at hh
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => abs_sum_le_sum_abs _ _).trans ?_)
  simp only [abs_mul]
  exact (le_abs_self _).trans hh

theorem bound_scale {F : α → β → ℝ} (h : Bound F c) (hd : 0 ≤ d) :
    Bound (fun x y => d * F x y) (d*c) := by
  refine ⟨mul_nonneg hd h.1, fun u v => ?_⟩
  simp only [mul_assoc, ← mul_sum, abs_mul, abs_of_nonneg hd]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (h.2 u v) hd

variable [Fintype J]

theorem slot_restrict {e : V → W} (he : Function.Injective e) {a : J} {F : (J → W) → ℝ}
    (h : Bound (Tensor.slot a F) c) :
    Bound (Tensor.slot a (fun x => F (e ∘ x))) c := by
  have hu : Function.Injective (fun x : {i // i ≠ a} → V => e ∘ x) :=
    fun x y hxy => funext fun i => he (congrFun hxy i)
  refine Eq.mp ?_ (bound_restrict he hu h)
  congr 1
  funext x y
  simp only [Tensor.slot]
  exact congrArg F (funext fun i => by by_cases hi : i = a <;> simp [hi])

theorem slot_iff_bend {a : J} {F : (J → V) → ℝ} :
    letI : Fintype {i // i = a} := Subtype.fintype (fun i => i = a)
    Bound (Tensor.slot a F) c ↔ Bound (bend (fun i => i = a) F) c := by
  let : Fintype {i // i = a} := Subtype.fintype (fun i => i = a)
  let E : ({i // i = a} → V) ≃ V :=
    ⟨fun f => f ⟨a, rfl⟩, fun x _ => x, fun f => funext fun i => by
      obtain ⟨i, rfl⟩ := i
      rfl, fun _ => rfl⟩
  have he (u : {i // i = a} → V) (v) : Tensor.slot a F (E u) v =
      bend (fun i => i = a) F u v := by
    refine congrArg F (funext fun i => ?_)
    by_cases hi : i = a
    · subst i
      simp [E]
    · simp [hi]
  constructor
  · intro h
    have hh := isCross_bound.equiv h E (Equiv.refl _)
    simpa only [Equiv.refl_apply, he] using hh
  · intro h
    have hh := isCross_bound.equiv h E.symm (Equiv.refl _)
    simpa only [Equiv.refl_apply, ← he, E.apply_symm_apply] using hh

theorem slot_act {a : J} {F : (J → V) → ℝ} {M : J → V → V → ℝ}
    (hM : ∀ i, Bound (M i) 1) (h : Bound (Tensor.slot a F) c) :
    Bound (Tensor.slot a (act M F)) c := by
  have ht := bound_act (m := fun _ => 1) (T := F) hM (fun i => i = a) ((slot_iff_bend (F := F) (a := a) (c := c)).mp h)
  rw [prod_const_one, one_mul] at ht
  exact (slot_iff_bend (F := act M F) (a := a) (c := c)).mpr ht

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
