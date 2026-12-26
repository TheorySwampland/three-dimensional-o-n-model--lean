module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Definition

/-! A finitely supported dose has a continuous action on the infinite
pair of samples. Restriction to a volume containing its support
preserves the tilt, and a word inside the volume loses no labels. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free

open Filter

theorem action_add (v w : Dose) (s : Sample Site) :
    action (v + w) s = action v s + action w s :=
  Finsupp.sum_add_index' (f := v) (g := w) (h := fun i c => c * overlap s i)
    (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

theorem action_smul (c : ℝ) (v : Dose) (s : Sample Site) :
    action (c • v) s = c * action v s := by
  refine (Finsupp.sum_smul_index (g := v) (b := c) (h := fun i a => a * overlap s i)
    (fun _ => zero_mul _)).trans ?_
  simp only [action, Finsupp.sum, Finset.mul_sum, mul_assoc]

@[simp] theorem action_zero (s : Sample Site) : action 0 s = 0 := by
  simp [action]

theorem continuous_action (v : Dose) : Continuous (action v) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_overlap i)

theorem continuous_tilt (v : Dose) : Continuous (tilt v) :=
  (continuous_action v).rexp

theorem tilt_add (v w : Dose) (s : Sample Site) : tilt (v + w) s = tilt v s * tilt w s := by
  rw [tilt, action_add, Real.exp_add]
  rfl

@[simp] theorem tilt_zero (s : Sample Site) : tilt 0 s = 1 := by
  rw [tilt, action_zero, Real.exp_zero]

theorem tilt_pos (v : Dose) (s : Sample Site) : 0 < tilt v s := Real.exp_pos _

variable (Λ : Finset Site)

theorem field_add (v w : Dose) : field Λ (v + w) = field Λ v + field Λ w := rfl

theorem field_neg (v : Dose) : field Λ (-v) = -field Λ v := rfl

@[simp] theorem field_zero : field Λ 0 = 0 := rfl

theorem field_abs (v : Dose) : field Λ |v| = |field Λ v| := rfl

theorem field_nonneg {v : Dose} (hv : 0 ≤ v) : 0 ≤ field Λ v := fun i => hv i.val

theorem field_smul (c : ℝ) (v : Dose) : field Λ (c • v) = c • field Λ v := rfl

theorem word_spin_restrict (p n : List (Bool × ↥Λ)) (s : Sample Site) :
    word (spin (restrict Λ s)) p n = word (spin s) (cast Λ p) (cast Λ n) := by
  have he : spin (restrict Λ s) = spin s ∘ (fun x : Bool × ↥Λ => (x.1, x.2.val)) := by
    funext x
    rcases x with ⟨(_|_), i⟩ <;> rfl
  simp only [word, cast, List.map_map, he]

theorem word_folded_restrict (p n : List (Bool × ↥Λ)) (s : Sample Site) :
    word (folded (restrict Λ s)) p n = word (folded s) (cast Λ p) (cast Λ n) := by
  have he : folded (restrict Λ s) = folded s ∘ (fun x : Bool × ↥Λ => (x.1, x.2.val)) := by
    funext x
    rcases x with ⟨(_|_), i⟩ <;> rfl
  simp only [word, cast, List.map_map, he]

variable {Λ} {v : Dose} {p : Legs}

theorem trim_cons {i : Site} (hi : i ∈ Λ) (l : Bool) (p : Legs) :
    trim Λ ((l, i) :: p) = (l, ⟨i, hi⟩) :: trim Λ p := by
  simp [trim, hi]

theorem cast_trim (hp : Inside Λ p) : cast Λ (trim Λ p) = p := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    rcases x with ⟨l, i⟩
    have hi : i ∈ Λ := hp _ List.mem_cons_self
    rw [trim_cons hi]
    exact congrArg ((l, i) :: ·) (ih (fun a ha => hp a (List.mem_cons_of_mem _ ha)))

theorem inside_eventually (p : Legs) : ∀ᶠ Λ : Finset Site in atTop, Inside Λ p := by
  filter_upwards [eventually_ge_atTop (p.map Prod.snd).toFinset] with Λ h x hx
  exact h (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩))

/-- Extend the sum over the support by zero before restricting to the volume. -/
theorem sum_field (hv : v.support ⊆ Λ) (f : Site → ℝ) :
    (∑ i : ↥Λ, field Λ v i * f i.val) = ∑ i ∈ v.support, v i * f i := by
  have hs := Finsupp.sum_of_support_subset v hv (fun i a => a * f i) (fun _ _ => zero_mul _)
  exact (Finset.sum_subtype Λ (fun _ => Iff.rfl) (fun i => v i * f i)).symm.trans hs.symm

theorem tilt_restrict (hv : v.support ⊆ Λ) (s : Sample Site) :
    Replica.tilt (field Λ v) (restrict Λ s) = tilt v s :=
  congrArg Real.exp (sum_field hv (overlap s))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free
