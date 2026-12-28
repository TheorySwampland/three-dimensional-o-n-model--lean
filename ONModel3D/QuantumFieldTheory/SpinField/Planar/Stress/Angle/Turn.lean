module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Pin.Front
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Definition

/-! Split the outer wall into six faces and straighten each one
by a lattice automorphism fixing the two concentric boxes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle

open StatisticalMechanics StatisticalMechanics.PhaseDiagram NonGaussian
open XY.Current (internalBonds mem_internal)

open Directional

def turn (d : Fin 3 × Bool) (x : Site) : Site :=
  fun i => if d.2 then x (Equiv.swap 0 d.1 i) else -x (Equiv.swap 0 d.1 i)

theorem turn_turn (d : Fin 3 × Bool) (x : Site) : turn d (turn d x) = x := by
  funext i
  by_cases hd : d.2 <;> simp [turn,hd]

theorem turn_box (d : Fin 3 × Bool) {x : Site} {n : ℕ} :
    x ∈ box n ↔ turn d x ∈ box n := by
  have h (y : Site) (hy : y ∈ box n) : turn d y ∈ box n := by
    rw [Pressure.box_mem_iff] at hy ⊢
    intro i
    specialize hy (Equiv.swap 0 d.1 i)
    unfold turn
    split <;> omega
  exact ⟨h x,fun hx => turn_turn d x ▸ h _ hx⟩

theorem turn_step (d : Fin 3 × Bool) (x : Site) (k : Fin 3) :
    turn d (x + Pi.single k 1) ∈ adjacent (turn d x) := by
  let σ := Equiv.swap 0 d.1
  have hs (j : Fin 3) : σ j = k ↔ j = σ k := by
    exact (σ.injective.eq_iff : σ (σ j) = σ k ↔ σ j = k).symm.trans
      (by simp [σ])
  rw [mem_adjacent]
  refine ⟨σ k, ?_⟩
  dsimp [σ] at hs ⊢
  by_cases hd : d.2
  · left
    funext j
    simp [turn,hd,Pi.single_apply,hs]
  · right
    funext j
    simp [turn,hd,Pi.single_apply,hs]
    abel

theorem turn_adjacent (d : Fin 3 × Bool) (x y : Site) :
    y ∈ adjacent x ↔ turn d y ∈ adjacent (turn d x) := by
  have h (u v : Site) (h : v ∈ adjacent u) : turn d v ∈ adjacent (turn d u) := by
    obtain ⟨i,rfl|rfl⟩ := mem_adjacent.mp h
    · exact turn_step d u i
    · apply adjacent_symm
      have ht := turn_step d (u - Pi.single i 1) i
      rwa [show u - Pi.single i 1 + Pi.single i 1 = u from sub_add_cancel _ _] at ht
  exact ⟨h x y,fun hy => by simpa only [turn_turn] using h _ _ hy⟩

def turnEquiv (d : Fin 3 × Bool) (n : ℕ) : ↥(box n) ≃ ↥(box n) where
  toFun x := ⟨turn d x.val,(turn_box d).mp x.property⟩
  invFun x := ⟨turn d x.val,(turn_box d).mp x.property⟩
  left_inv x := Subtype.ext (turn_turn d x.val)
  right_inv x := Subtype.ext (turn_turn d x.val)

def side (n : ℕ) (d : Fin 3 × Bool) : Finset Site :=
  (box n).filter fun x => turn d x ∈ front n

theorem mem_side {n : ℕ} {x : Site} {d : Fin 3 × Bool} :
    x ∈ side n d ↔ turn d x ∈ front n := by
  rw [side, Finset.mem_filter]
  exact and_iff_right_of_imp fun h => (turn_box d).mpr (mem_front.mp h).1

theorem side_subset {n : ℕ} (hn : 1 ≤ n) (d : Fin 3 × Bool) :
    side n d ⊆ cubeWall n := by
  intro x h
  obtain ⟨hb,he⟩ := mem_front.mp (mem_side.mp h)
  refine Finset.mem_sdiff.mpr ⟨(turn_box d).mpr hb,?_⟩
  intro hi
  have := (Pressure.box_mem_iff _ _).mp ((turn_box d).mp hi) 0
  omega

theorem exists_side {n : ℕ} (x : Site) (hx : x ∈ cubeWall n) : ∃ d, x ∈ side n d := by
  obtain ⟨hb,hn⟩ := Finset.mem_sdiff.mp hx
  rw [Pressure.box_mem_iff] at hn
  push Not at hn
  obtain ⟨j,hj⟩ := hn
  have := (Pressure.box_mem_iff _ _).mp hb j
  rcases (show x j = n ∨ x j = -(n : ℤ) by omega) with he|he
  · refine ⟨(j,true),mem_side.mpr (mem_front.mpr ⟨(turn_box _).mp hb,?_⟩)⟩
    simp [turn,he]
  · refine ⟨(j,false),mem_side.mpr (mem_front.mpr ⟨(turn_box _).mp hb,?_⟩)⟩
    simp [turn,he]

theorem uniformCross_side {n r : ℕ} {C : ℝ} (d : Fin 3 × Bool)
    (h : UniformCross (box n) (box r) (front n) C) :
    UniformCross (box n) (box r) (side n d) C := by
  intro t ht
  let e := turnEquiv d n
  have ha : supported (box n) (box r) t = supported (box n) (box r) t ∘ e := by
    funext x
    change (if x.val ∈ box r then t else 0) = if turn d x.val ∈ box r then t else 0
    simp only [← turn_box]
  have hb : supported (box n) (side n d) t = supported (box n) (front n) t ∘ e := by
    funext x
    change (if x.val ∈ side n d then t else 0) = if turn d x.val ∈ front n then t else 0
    simp only [mem_side]
  rw [ha, hb, latticeCross_equiv e (fun _ _ => turn_adjacent d _ _)]
  exact h t ht

theorem uniformCross_wall {n r : ℕ} {C : ℝ} (hn : 1 ≤ n)
    (h : UniformCross (box n) (box r) (front n) C) :
    UniformCross (box n) (box r) (cubeWall n) (6 * C) := by
  simpa using uniformCross_cover (side n) (side_subset hn) exists_side (fun d => uniformCross_side d h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle
end
