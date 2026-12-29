module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Cover.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Cover.Tile

/-! An oriented finite box separates a record on one side of the
plane from every record on the other side. The doubled covering
cubes stay away from both the plane and the enclosed record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Power.Grid

open Finset StatisticalMechanics PhaseDiagram.Pressure
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open Stress.Fixed.Construction.Displacement.Report.Layer.Ramp (mem_rect)
open Recovery.Block
open Recovery.Block.Screen (region Separates)
open scoped Classical

variable {a : ℤ} {B s R : ℕ} {x y : Site}

/-- The side facing the plane is moved inwards to distance `20*s`. -/
def frame (a : ℤ) (R s : ℕ) : Site × Site :=
  (fun i => if i = 0 ∧ a = 1 then 20*(s:ℤ) else -(R:ℤ),
    fun i => if i = 0 ∧ a = -1 then -20*(s:ℤ) else (R:ℤ))

private theorem frame_limits (a : ℤ) (R s : ℕ) (i : Fin 3) :
    -(R:ℤ) ≤ (frame a R s).1 i ∧ (frame a R s).2 i ≤ (R:ℤ) := by
  constructor <;> simp only [frame] <;> split <;> omega

theorem mem_frame (ha : a = 1 ∨ a = -1) :
    x ∈ rect (frame a R s) ↔ x ∈ box R ∧ 20*(s:ℤ) ≤ a*x 0 := by
  rw [mem_rect, box_mem_iff]
  constructor
  · intro hx
    refine ⟨fun i => ⟨(frame_limits a R s i).1.trans (hx i).1,
      (hx i).2.trans (frame_limits a R s i).2⟩, ?_⟩
    rcases ha with rfl|rfl
    · simpa [frame] using (hx 0).1
    · have h := (hx 0).2
      simp [frame] at h ⊢
      omega
  rintro ⟨hx,hx₀⟩ i
  by_cases hi : i = 0
  · subst i
    have h := hx 0
    rcases ha with rfl|rfl <;> simp [frame] at hx₀ ⊢ <;> omega
  · simpa [frame,hi] using hx i

private theorem frame_neighborhood (ha : a = 1 ∨ a = -1)
    (hx : x ∈ neighborhood (rect (frame a R s))) :
    x ∈ box (R+1) ∧ 20*(s:ℤ)-1 ≤ a*x 0 := by
  refine ⟨(box_mem_iff _ _).mpr fun i => ?_, ?_⟩
  · have hm := Cover.margin hx i
    obtain ⟨hl,hu⟩ := frame_limits a R s i
    omega
  have h := Cover.margin hx 0
  rcases ha with rfl|rfl <;> simp [frame] at h ⊢ <;> omega

private theorem near_axis (ha : a = 1 ∨ a = -1) {r : ℕ}
    (hx : x ∈ move y (box r)) : a*y 0 - (r:ℤ) ≤ a*x 0 := by
  have h := Cover.mem_cube.mp hx 0
  rcases ha with rfl|rfl <;> simp <;> omega

private theorem clear (ha : a = 1 ∨ a = -1) (hy : y ∈ box (B*s))
    (hy₀ : 400*(s:ℤ) ≤ a*y 0) (hx : x ∈ move y (box (4*s))) :
    x ∈ rect (frame a ((B+10)*s) s) := by
  refine (mem_frame ha).mpr ⟨(box_mem_iff _ _).mpr fun i => ?_,?_⟩
  · have h := (box_mem_iff _ _).mp hy i
    have h' := Cover.mem_cube.mp hx i
    rw [Nat.add_mul]
    omega
  have h := near_axis ha hx
  omega

/-- The same grid separates the given record from every record in the
closed opposite half-space. Both signs use the same size bound. -/
theorem geometry (ha : a = 1 ∨ a = -1) (hs : 1 ≤ s) (hB : 1000 ≤ B)
    (P : Finset Site) (hP : P ⊆ box (B*s)) (haxis : ∀ y ∈ P, 400*(s:ℤ) ≤ a*y 0) :
    ∃ T V : Finset Site, Cover.bounded T s ∧ T.card ≤ (100*(B+1))^3 ∧
      region T (2*s) ⊆ box (2*B*s) ∧
      (∀ x ∈ region T (2*s), 8*(s:ℤ) ≤ a*x 0) ∧
      (∀ x ∈ region T (2*s), ∀ y ∈ P, y ∉ move x (box s)) ∧
      ∀ E : Finset Site, (∀ z ∈ E, a*z 0 ≤ 0) → Separates T s P E V := by
  let V := rect (frame a ((B+10)*s) s)
  let W := neighborhood V \ V
  let T := Cover.grid 0 s W
  let G := (box (2*B*s)).filter fun x =>
    8*(s:ℤ) ≤ a*x 0 ∧ ∀ y ∈ P, y ∉ move x (box s)
  have hG : ∀ z ∈ W, move z (box (3*s)) ⊆ G := by
    intro z hz x hx
    have ⟨hzB,hza⟩ := frame_neighborhood ha (mem_sdiff.mp hz).1
    refine mem_filter.mpr ⟨(box_mem_iff _ _).mpr fun j => ?_,?_,?_⟩
    · have h := (box_mem_iff _ _).mp hzB j
      have h' := Cover.mem_cube.mp hx j
      have hl := Int.ofNat_le.mpr (Nat.mul_le_mul_right s (show B+14 ≤ 2*B by omega))
      rw [Nat.add_mul] at h hl
      omega
    · have h := near_axis ha hx
      omega
    · intro y hy hyx
      exact (mem_sdiff.mp hz).2
        (clear ha (hP hy) (haxis y hy) (Cover.reverse (Cover.add hx hyx (by omega))))
  have hsub : region T (2*s) ⊆ G := by
    intro x hx
    obtain ⟨c,hc,hx⟩ := mem_biUnion.mp hx
    exact Cover.grid_inside 0 hG c hc hx
  have hcard : T.card ≤ (100*(B+1))^3 := by
    have hW : W ⊆ move 0 (box ((0+2)*((B+11)*s))) := by
      intro z hz
      have h := (box_mem_iff _ _).mp (frame_neighborhood ha (mem_sdiff.mp hz).1).1
      refine Cover.mem_cube.mpr fun i => ?_
      have hi := h i
      rw [Nat.add_mul B 10 s] at hi
      rw [Nat.add_mul B 11 s]
      simp only [Pi.zero_apply]
      omega
    refine (Cover.grid_card (L := B+11) hW le_rfl).trans ?_
    apply Nat.pow_le_pow_left
    omega
  have hh (x) (hx : x ∈ region T (2*s)) := mem_filter.mp (hsub hx)
  refine ⟨T,V,Cover.grid_bounded 0 s W,hcard,fun x hx => (hh x hx).1,
    fun x hx => (hh x hx).2.1,fun x hx => (hh x hx).2.2,?_⟩
  intro E hE
  refine ⟨Cover.grid_cover ..,disjoint_left.mpr ?_,.inl ⟨?_,disjoint_left.mpr ?_⟩⟩
  · intro z hz he
    have h₀ := (hh z hz).2.1
    have h₁ := hE z he
    omega
  · intro y hy
    exact clear ha (hP hy) (haxis y hy) (Cover.mem_cube.mpr fun j => by omega)
  · intro z hz he
    have h₀ := ((mem_frame ha).mp hz).2
    have h₁ := hE z he
    omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Power.Grid
end
