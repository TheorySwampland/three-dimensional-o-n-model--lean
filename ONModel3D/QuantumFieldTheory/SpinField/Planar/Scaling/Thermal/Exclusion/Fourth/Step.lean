module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth.Route

/-! The same transfer step bounds both bases. In the real basis a
wrong partner is impossible. In the character basis we retain only
the prescribed closing leg and the moves along interaction edges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open scoped Topology ComplexConjugate

open Finset

variable {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype V]

def move (m : Bool) (r : I → Option (Fin 2)) (p q : I → V) (s : Finset I)
    (i j : I) (f : I → Fin 2) : ℝ :=
  if r j = none then
    (if p j = p i ∧ f j = dual m (paint m r f i) then
      term m r (Function.update p i (q j)) q (s.erase j) f else 0) +
    (if q j = p i ∧ f j = paint m r f i then
      term m r (Function.update p i (p j)) q (s.erase j) f else 0)
  else 0

def step (m : Bool) (r : I → Option (Fin 2)) (p q : I → V) (s : Finset I)
    (i : I) (f : I → Fin 2) :=
  (if q i = p i then term m r p q (s.erase i) f else 0) +
    ∑ j ∈ s.erase i, move m r p q s i j f

variable {r : I → Option (Fin 2)} {p q : I → V} {s : Finset I} {i j : I} {f : I → Fin 2}

private theorem move_nonneg (m : Bool) (r : I → Option (Fin 2)) (p q : I → V)
    (s : Finset I) (i j : I) (f : I → Fin 2) : 0 ≤ move m r p q s i j f :=
  ite_nonneg (add_nonneg (ite_nonneg (term_nonneg ..) le_rfl)
    (ite_nonneg (term_nonneg ..) le_rfl)) le_rfl

private theorem move_real (hi : i ∈ s) (hr : r i ≠ none)
    (hv : Valid r p q (paint false r f) s) (hj : j ∈ s.erase i) :
    through false p q (paint false r f) s i j = move false r p q s i j f := by
  classical
  by_cases hn : r j = none
  · have he : f j = paint false r f j := by simp [paint, hn]
    unfold move through
    rw [ite_eq_left hn, he]
    simp only [dual_real]
    congr 1
    · by_cases h : p j = p i ∧ paint false r f j = paint false r f i
      · have hm := hv.receive hi hr hj h.2 (q j) (.inl ⟨h.1,rfl⟩)
        simp [term,h,hm.2]
      · simp [h]
    · by_cases h : q j = p i ∧ paint false r f j = paint false r f i
      · have hm := hv.receive hi hr hj h.2 (p j) (.inr ⟨h.1,rfl⟩)
        simp [term,h,hm.2]
      · simp [h]
  · have h₁ : ¬(p j = p i ∧ paint false r f j = paint false r f i) :=
      fun h => hn (hv.receive hi hr hj h.2 (q j) (.inl ⟨h.1,rfl⟩)).1
    have h₂ : ¬(q j = p i ∧ paint false r f j = paint false r f i) :=
      fun h => hn (hv.receive hi hr hj h.2 (p j) (.inr ⟨h.1,rfl⟩)).1
    simp [move, through, hn, h₁, h₂]

private theorem move_character (r : I → Option (Fin 2)) (p q : I → V)
    (s : Finset I) (i j : I) (f : I → Fin 2) :
    move true r p q s i j f ≤ through true p q (paint true r f) s i j := by
  unfold move through
  split
  · rename_i hn
    have he : f j = paint true r f j := by simp [paint, hn]
    rw [he]
    simp only [term_true, le_refl]
  · exact add_nonneg (ite_nonneg (read_nonneg ..) le_rfl) (ite_nonneg (read_nonneg ..) le_rfl)

theorem step_real (p q : I → V) (hi : i ∈ s) (hr : r i ≠ none) (f : I → Fin 2) :
    (1 + (degree p q s i : ℝ)) * term false r p q s f ≤ step false r p q s i f := by
  classical
  by_cases h : Valid r p q (paint false r f) s
  · have ht : term false r p q s f = read false p q (paint false r f) s := by simp [term,h]
    have hu : term false r p q (s.erase i) f = read false p q (paint false r f) (s.erase i) := by
      simp [term, h.mono (erase_subset i s)]
    rw [ht, recurse false p q _ hi, step, hu]
    exact le_of_eq (congrArg (_ + ·) (sum_congr rfl fun _ hj => move_real hi hr h hj))
  · have ht : term false r p q s f = 0 := by simp [term,h]
    rw [ht, mul_zero]
    exact add_nonneg (ite_nonneg (term_nonneg ..) le_rfl) (sum_nonneg fun _ _ => move_nonneg ..)

theorem step_character (r : I → Option (Fin 2)) (p q : I → V) (hi : i ∈ s)
    (f : I → Fin 2) :
    step true r p q s i f ≤ (1 + (degree p q s i : ℝ)) * term true r p q s f := by
  rw [term_true, recurse true p q _ hi, step, term_true]
  exact add_le_add le_rfl (sum_le_sum fun _ _ => move_character ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth
end
