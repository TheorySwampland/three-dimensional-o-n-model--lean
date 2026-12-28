module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail.Step

/-! A path with the physical layer of each jump recorded. A jump
updates the common charge in one of the two orientations. The same
positive linear functional acts on every choice of terminal weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return

open Filter StatisticalMechanics Susceptibility.Average
open Current.Field.Trail (Weight Radius Column hold hold_mono hold_nonneg step step_apply step_sum full)
open scoped Topology

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (R : Rotor V E)

/-- Terminal readings, indexed by the charge transferred by the path. -/
abbrev Family (V : Type) := (V → ℤ) → Weight V

abbrev Table (V : Type) := V → Family V

def source (i : V) : Family V →ₗ[ℝ] Table V where
  toFun F x A := if x = i then hold x (F A) else 0
  map_add' F G := by
    funext x A
    by_cases hx : x = i <;> simp [hx]
  map_smul' c F := by
    funext x A
    by_cases hx : x = i <;> simp [hx]

def move : Module.End ℝ (Table V) where
  toFun T x A :=
    ∑ y, R.base.jump x y • hold x (T y A + T y (A + unit x - unit y))
  map_add' T U := by
    funext x A
    simp only [Pi.add_apply,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by rw [add_add_add_comm,map_add,smul_add]
  map_smul' c T := by
    funext x A
    simp only [RingHom.id_apply,Pi.smul_apply,← smul_add,map_smul,Finset.smul_sum,smul_comm _ c]

omit [Fintype V] in
theorem source_apply (i : V) (F : Family V) (x : V) (A : V → ℤ) :
    source i F x A = if x = i then hold x (F A) else 0 := rfl

theorem move_apply (T : Table V) (x : V) (A : V → ℤ) :
    move R T x A = ∑ y, R.base.jump x y • hold x (T y A + T y (A + unit x - unit y)) := rfl

theorem move_mono : Monotone (move R) := by
  intro T U h x A
  rw [move_apply,move_apply]
  exact Finset.sum_le_sum fun y _ => smul_le_smul_of_nonneg_left
    (hold_mono x (add_le_add (h y _) (h y _))) (R.base.jump_nonneg _ _)

theorem move_pow_mono (n : ℕ) : Monotone (move R ^ n) := by
  induction n with
  | zero => exact monotone_id
  | succ n ih =>
    rw [pow_succ']
    exact (move_mono R).comp ih

/-- The root is counted as the first hold even for a zero-step path. -/
def term (i : V) (n : ℕ) (x : V) (A : V → ℤ) (q : Radius V) : Family V →ₗ[ℝ] ℝ where
  toFun F := (move R ^ n) (source i F) x A q
  map_add' F G := by simp only [map_add,Pi.add_apply,ContinuousMap.add_apply]
  map_smul' c F := by
    simp only [map_smul,Pi.smul_apply,ContinuousMap.smul_apply,RingHom.id_apply]

theorem term_nonneg (i : V) (n : ℕ) (x : V) (A : V → ℤ) (q : Radius V)
    {F : Family V} (hF : 0 ≤ F) : 0 ≤ term R i n x A q F := by
  have hs : 0 ≤ source i F := by
    intro y B
    rw [source_apply]
    exact ite_nonneg (hold_nonneg y (hF B)) le_rfl
  have h := move_pow_mono R n hs
  rw [map_zero] at h
  exact h x A q

theorem term_mono (i : V) (n : ℕ) (x : V) (A : V → ℤ) (q : Radius V) :
    Monotone (term R i n x A q) := by
  intro F G h
  have hp := term_nonneg R i n x A q (sub_nonneg.mpr h)
  rwa [map_sub,sub_nonneg] at hp

/-- Sum over ordered paths with any number of jumps. -/
def lift (i : V) (F : Family V) (x : V) (A : V → ℤ) (q : Radius V) : ℝ :=
  ∑' n, term R i n x A q F

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return
end
