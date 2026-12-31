module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Slot.Product

/-! A local product tested by a bounded table remains a bounded
table in each individual slot. Thus a physical identity proved on
points in that slot extends to arbitrary normal measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial

open Network Network.Flow Function
open Slot (Mass Local point)

variable {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ] {n : ℕ}

def Tested (f : N Ω → ℝ) : Prop :=
  ∃ L : Table.Map Ω, ∀ M, f M = N.eval _ M L

theorem Tested.ext {f g : N Ω → ℝ} (hf : Tested f) (hg : Tested g)
    (h : ∀ x, f (N.dirac x) = g (N.dirac x)) : f = g := by
  obtain ⟨P,hP⟩ := hf
  obtain ⟨Q,hQ⟩ := hg
  have he : P = Q := Table.ext fun x => by
    rw [← N.eval_dirac,← hP,h,hQ,N.eval_dirac]
  exact funext fun M => (hP M).trans (he.symm ▸ (hQ M).symm)

theorem swap (M : N Ω) (N' : N Λ) (L : Table.Map (Ω × Λ)) :
    N.eval _ (N.product M N') L =
      N.eval _ N' (N.average M (N.pre Prod.swap measurable_swap L)) := by
  have he : N.reindex Prod.swap measurable_swap (N.product N' M) = N.product M N' :=
    N.product_swap N' M
  rw [← he,N.eval_reindex,N.eval_product]

theorem tuple_tested (Y : Fin n → N Ω) (i : Fin n) (L : Table.Map (Fin n → Ω)) :
    Tested (fun M => N.eval _ (N.tuple (update Y i M)) L) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    let V := N.pre N.prepend N.measurable_prepend L
    cases i using Fin.cases with
    | zero =>
      refine ⟨N.average (N.tuple (Fin.tail Y)) V,fun M => ?_⟩
      dsimp only
      rw [N.tuple,update_self,Fin.tail_update_zero,N.eval_reindex,N.eval_product]
    | succ i =>
      obtain ⟨P,hP⟩ := ih (Fin.tail Y) i
        (N.average (Y 0) (N.pre Prod.swap measurable_swap V))
      refine ⟨P,fun M => ?_⟩
      dsimp only
      rw [N.tuple,update_of_ne i.succ_ne_zero.symm,Fin.tail_update_succ,
        N.eval_reindex,swap]
      exact hP M

variable {κ : Type} {F : Frame κ} {u v : ℝ}

theorem product_tested (S : Placement.Layout F u v n) (η : Wide)
    (hA : 1 ≤ F.protect) (hu : u < 1/2) (Y : Fin n → Mass F u)
    (i : Fin n) (L : Table.Map (Local F v)) :
    Tested (fun M => N.eval _ (S.product η hA hu (update Y i M)) L) :=
  tuple_tested Y i (N.pull S.assemble (fun x => S.ratio x η.val)
    S.measurable_assemble (S.measurable_ratio _) (S.cost_pos _).le
    (fun x => S.ratio_le x hA hu η.nonneg) L)

theorem Tested.ext_point (η : Wide) {f g : Mass F u → ℝ} (hf : Tested f) (hg : Tested g)
    (h : ∀ w, f (point η w) = g (point η w)) : f = g := by
  refine hf.ext hg (fun w => ?_)
  obtain ⟨P,hP⟩ := hf
  obtain ⟨Q,hQ⟩ := hg
  have he := h w
  rw [hP,hQ,point,map_smul,_root_.smul_apply,_root_.smul_apply,smul_eq_mul,smul_eq_mul] at he
  rw [hP,hQ]
  exact mul_left_cancel₀ (Slot.price_pos F η.val w.val).ne' he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial
end
