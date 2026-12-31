module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Algebra

/-! Joint readings on two networks at one width. Both projections
are contractions and commute with every loss of width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint

open Table (Map)

variable {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]

def left : Map (Ω ⊕ Λ) →L[ℝ] Map Ω :=
  pullback Sum.inl measurable_inl (fun _ => 1) measurable_const zero_le_one
    (fun _ => (abs_one : |(1:ℝ)| = 1).le)

def right : Map (Ω ⊕ Λ) →L[ℝ] Map Λ :=
  pullback Sum.inr measurable_inr (fun _ => 1) measurable_const zero_le_one
    (fun _ => (abs_one : |(1:ℝ)| = 1).le)

@[simp] theorem left_apply (x : Map (Ω ⊕ Λ)) (ω : Ω) : left x ω = x (.inl ω) := one_mul _
@[simp] theorem right_apply (x : Map (Ω ⊕ Λ)) (t : Λ) : right x t = x (.inr t) := one_mul _

theorem left_le (x : Map (Ω ⊕ Λ)) : ‖left x‖ ≤ ‖x‖ :=
  (Table.norm_le (norm_nonneg _)).mpr fun ω => by rw [left_apply]; exact Table.norm_eval_le x _

theorem right_le (x : Map (Ω ⊕ Λ)) : ‖right x‖ ≤ ‖x‖ :=
  (Table.norm_le (norm_nonneg _)).mpr fun t => by rw [right_apply]; exact Table.norm_eval_le x _

theorem ext {x y : Map (Ω ⊕ Λ)} (hl : left x = left y) (hr : right x = right y) : x = y := by
  apply Table.ext
  rintro (ω|t)
  · rw [← left_apply,← left_apply,hl]
  · rw [← right_apply,← right_apply,hr]

def pair : Map Ω × Map Λ →L[ℝ] Map (Ω ⊕ Λ) :=
  let hb (x : Map Ω × Map Λ) : ∀ t, ‖Sum.elim x.1 x.2 t‖ ≤ ‖x‖ := by
    rintro (ω|t)
    · exact (Table.norm_eval_le x.1 ω).trans (norm_fst_le x)
    · exact (Table.norm_eval_le x.2 t).trans (norm_snd_le x)
  LinearMap.mkContinuous
    { toFun := fun x => Table.ofBound (Sum.elim x.1 x.2)
        ((Table.measurable x.1).sumElim (Table.measurable x.2)) ‖x‖ (hb x)
      map_add' := fun _ _ => Table.ext (by rintro (_|_) <;> rfl)
      map_smul' := fun _ _ => Table.ext (by rintro (_|_) <;> rfl) }
    1 fun x => by rw [one_mul]; exact (Table.norm_le (norm_nonneg x)).mpr (hb x)

@[simp] theorem left_pair (x : Map Ω × Map Λ) : left (pair x) = x.1 :=
  Table.ext fun ω => by rw [left_apply]; rfl

@[simp] theorem right_pair (x : Map Ω × Map Λ) : right (pair x) = x.2 :=
  Table.ext fun t => by rw [right_apply]; rfl

variable {c : Ω → ℝ} {d : Λ → ℝ} (hc : ∀ ω, 0 ≤ c ω) (hd : ∀ t, 0 ≤ d t)
    (hm : Measurable c) (hn : Measurable d)

omit [MeasurableSpace Ω] [MeasurableSpace Λ] in
theorem nonneg (hc : ∀ ω, 0 ≤ c ω) (hd : ∀ t, 0 ≤ d t) : ∀ i, 0 ≤ Sum.elim c d i := by
  rintro (ω|t)
  · exact hc ω
  · exact hd t

theorem left_relax (u v : ℝ) (x : Map (Ω ⊕ Λ)) :
    left (Table.relax (Sum.elim c d) (nonneg hc hd) (hm.sumElim hn) u v x) =
      Table.relax c hc hm u v (left x) := by
  ext ω
  rw [left_apply,Table.relax_apply,Table.relax_apply,left_apply]
  rfl

theorem right_relax (u v : ℝ) (x : Map (Ω ⊕ Λ)) :
    right (Table.relax (Sum.elim c d) (nonneg hc hd) (hm.sumElim hn) u v x) =
      Table.relax d hd hn u v (right x) := by
  ext t
  rw [right_apply,Table.relax_apply,Table.relax_apply,right_apply]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint
end
