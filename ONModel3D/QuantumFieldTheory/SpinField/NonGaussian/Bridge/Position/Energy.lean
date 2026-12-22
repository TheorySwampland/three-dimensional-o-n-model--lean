module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Position.Fold
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Graph

/-! Fold the interaction on a mirror-symmetric finite graph. Every edge
joining the open sides is self-reflected. Its cosine is twice a cosine
square minus one, giving a common constant and a positive coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Position.Fold

open MeasureTheory StatisticalMechanics.PhaseDiagram XY

variable {I E : Type} (F : Fold I)

def commonSide (u v : I) : Prop :=
  (F.level u ≤ 0 ∧ F.level v ≤ 0) ∨ (0 ≤ F.level u ∧ 0 ≤ F.level v)

instance (u v : I) : Decidable (F.commonSide u v) := by unfold commonSide; infer_instance

def edgeWeight (u v : I) (c : ℝ) := if F.commonSide u v then c else 2*c

def edgeConstant (u v : I) (c : ℝ) := if F.commonSide u v then 0 else -c

def leftWord (u v : I) : List (Option I × Option I) :=
  [(some (F.rep u),some (F.rep v))]

def rightWord (u v : I) : List (Option I × Option I) :=
  if F.commonSide u v then [(F.pin u,F.pin v)] else [(F.pin u,none),(F.pin u,none)]

theorem re_inv (v : Circle) : re v⁻¹ = re v := by simp [re]

theorem re_double (v : Circle) : re (v/v⁻¹) = 2 * (re v * re v) - 1 := by
  have h := real_add_pair v v 1
  simp only [div_self',mul_one,show re 1 = 1 by simp [re]] at h
  rw [div_inv_eq_mul]
  linarith

theorem re_phase (z : Pair I) (u : I) : re (F.phase z u) = re (F.offset z u) := by
  rw [phase]
  split
  · exact re_inv _
  · rfl

theorem re_phase_div (z : Pair I) {u v : I} (h : F.commonSide u v) :
    re (F.phase z u / F.phase z v) = re (z.2 (F.pin u) / z.2 (F.pin v)) := by
  rcases h with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · rw [F.phase_near z hu,F.phase_near z hv,offset,offset,div_div_div_cancel_right]
  · rw [F.phase_far z hu,F.phase_far z hv,inv_div_inv,← inv_div,re_inv,offset,offset,
      div_div_div_cancel_right]

theorem symmetric_edge (z : Pair I) (u v : I) :
    re (F.angles z u / F.angles z v) + re (F.angles z (F.mirror u) / F.angles z (F.mirror v)) =
      2 * re (F.center z u / F.center z v) * re (F.phase z u / F.phase z v) := by
  simp only [angles_apply,center_mirror,phase_mirror,mul_div_mul_comm]
  rw [inv_div_inv,← inv_div (F.phase z u) (F.phase z v),← div_eq_mul_inv,real_mul,real_div (F.center z u / F.center z v)]
  ring

theorem edge_identity (z : Pair I) (u v : I) (c : ℝ)
    (he : F.commonSide u v ∨ F.mirror u = v) :
    (c * re (F.angles z u / F.angles z v) +
      c * re (F.angles z (F.mirror u) / F.angles z (F.mirror v))) / 2 =
      F.edgeConstant u v c + F.edgeWeight u v c *
        (word (F.leftWord u v) z.1 * word (F.rightWord u v) z.2) := by
  rw [← mul_add,F.symmetric_edge]
  have hA : word (F.leftWord u v) z.1 = re (F.center z u / F.center z v) := by
    simp [word,leftWord,center]
  rw [edgeConstant,edgeWeight,hA,rightWord]
  by_cases hs : F.commonSide u v
  · rw [ite_eq_left hs,ite_eq_left hs,ite_eq_left hs,F.re_phase_div z hs]
    simp only [word,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    ring
  · rw [ite_eq_right hs,ite_eq_right hs,ite_eq_right hs,← he.resolve_left hs,
      F.center_mirror,F.phase_mirror,re_double,F.re_phase z u,div_self']
    simp only [word,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      show re 1 = 1 by simp [re],offset]
    ring

variable [Fintype E] (g : Graph I E)

def energy (z : I → Circle) : ℝ := ∑ e, g.coupling e * re (z (g.left e) / z (g.right e))

theorem angleWeight_eq (z : I → Circle) :
    angleWeight g.charge g.coupling 1 z = Real.exp (energy g z) := by
  simp only [angleWeight,Pi.one_apply,mul_one]
  rfl

/-- The two geometric requirements for the finite folding argument. -/
structure Compatible : Prop where
  edge : ∀ e, F.commonSide (g.left e) (g.right e) ∨ F.mirror (g.left e) = g.right e
  energy_eq : ∀ z, energy g (z ∘ F.mirror) = energy g z

def shift : ℝ := ∑ e, F.edgeConstant (g.left e) (g.right e) (g.coupling e)

def rate (e : E) : ℝ := F.edgeWeight (g.left e) (g.right e) (g.coupling e)

omit [Fintype E] in
theorem rate_nonneg (e : E) : 0 ≤ F.rate g e := by
  rw [rate,edgeWeight]
  split
  · exact g.nonneg _
  · exact mul_nonneg zero_le_two (g.nonneg _)

def interaction : C(Pair I,ℝ) :=
  potential (F.rate g) (fun e => F.leftWord (g.left e) (g.right e))
    (fun e => F.rightWord (g.left e) (g.right e))

theorem energy_fold (hg : F.Compatible g) (z : Pair I) :
    energy g (F.angles z) = F.shift g + F.interaction g z := by
  calc
    _ = (energy g (F.angles z) + energy g (F.angles z ∘ F.mirror)) / 2 := by
      rw [hg.energy_eq,add_self_div_two]
    _ = _ := by
      rw [energy,energy,← Finset.sum_add_distrib,Finset.sum_div,shift,interaction,
        potential_apply,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ => F.edge_identity z _ _ _ (hg.edge e)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Position.Fold
end
