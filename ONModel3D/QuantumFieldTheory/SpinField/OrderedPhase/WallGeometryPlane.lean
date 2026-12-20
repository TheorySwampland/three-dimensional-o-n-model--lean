module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WallGeometry

/-! Coordinate site and bond planes and the two face-diagonal orientations.
The height of a nearest-neighbour edge varies by at most one at a diagonal
plane. In the coordinate case an edge between the two open sides has its
endpoints exchanged by reflection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wall

open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation
  (signedPermutation signedPermutation_isometry axisReflection diagonalReflection Normal)

def halfMirror (n : Normal) (k : ℤ) {θ : Site → Site} (hθ : n.mirror k = θ) :
    Critical.Mirror Site where
  flip := θ
  twice := by rw [← hθ]; exact n.mirror_involutive k
  side := {x | k < n.ht x}
  disjoint := by
    intro x hx
    change k < n.ht x at hx
    change ¬ k < n.ht (θ x)
    rw [← hθ,n.ht_mirror]
    omega
  fixed := by
    intro x hx hy
    change ¬ k < n.ht x at hx
    change ¬ k < n.ht (θ x) at hy
    rw [← hθ,n.ht_mirror] at hy
    rw [← hθ,Normal.mirror,show k - n.ht x = 0 by omega,zero_smul,add_zero]

theorem halfMirror_closed (n : Normal) (k : ℤ) {θ : Site → Site}
    (hθ : n.mirror k = θ) (x : Site) :
    θ x ∉ (halfMirror n k hθ).side ↔ k ≤ n.ht x := by
  change (¬ k < n.ht (θ x)) ↔ _
  rw [← hθ,n.ht_mirror]
  omega

theorem halfMirror_sameHalf (n : Normal) (k : ℤ) {θ : Site → Site}
    (hθ : n.mirror k = θ) (x y : Site) :
    (halfMirror n k hθ).SameHalf x y ↔
      (k ≤ n.ht x ∧ k ≤ n.ht y) ∨ (n.ht x ≤ k ∧ n.ht y ≤ k) := by
  refine or_congr (and_congr (halfMirror_closed n k hθ x) (halfMirror_closed n k hθ y)) ?_
  change ((¬ k < n.ht x) ∧ (¬ k < n.ht y)) ↔ _
  exact and_congr not_lt not_lt

def axisPlane (i : Fin 3) (k : ℤ) : Plane where
  toMirror := halfMirror (Normal.axis i) k (Normal.axis_mirror i k)
  bonds := axisReflection_mapsBonds i k
  separates := by
    rintro ⟨x,l⟩
    rw [halfMirror_sameHalf]
    simp only [Normal.axis_ht,target,Pi.add_apply]
    by_cases hi : i = l
    · subst l
      rw [Pi.single_eq_same]
      by_cases hk : k = 2 * x i + 1
      · right
        change axisReflection i k x = x + Pi.single i 1
        funext j
        by_cases hj : j = i <;> simp [axisReflection,hj]
        omega
      · left
        omega
    · left
      rw [Pi.single_eq_of_ne hi]
      omega

def sitePlane (i : Fin 3) : Plane := axisPlane i 0

def bondPlane (i : Fin 3) : Plane := axisPlane i (-1)

def diagonalPlane (i j : Fin 3) (hij : i ≠ j) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) : Plane where
  toMirror := halfMirror (Normal.diag i j hij ε hε) 0 (Normal.diag_mirror i j hij ε hε 0)
  bonds := diagonalReflection_mapsBonds i j hij ε hε
  separates := by
    rintro ⟨x,l⟩
    left
    rw [halfMirror_sameHalf,target,map_add]
    let n := Normal.diag i j hij ε hε
    have hstep : -1 ≤ n.ht (Pi.single l 1) ∧ n.ht (Pi.single l 1) ≤ 1 := by
      by_cases hi : i = l
      · subst l
        simp [n,hij.symm]
      by_cases hj : j = l
      · subst l
        rcases hε with rfl | rfl <;> simp [n,hij]
      · simp [n,hi,hj]
    dsimp only [n] at hstep ⊢
    omega

theorem sitePlane_flip (i : Fin 3) : (sitePlane i).flip = axisReflection i 0 := rfl

theorem bondPlane_flip (i : Fin 3) : (bondPlane i).flip = axisReflection i (-1) := rfl

theorem diagonalPlane_flip (i j : Fin 3) (hij : i ≠ j) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    (diagonalPlane i j hij ε hε).flip = diagonalReflection i j ε 0 := rfl

theorem sitePlane_closedSide (i : Fin 3) : (sitePlane i).closedSide = {x | 0 ≤ x i} := by
  ext x
  refine (halfMirror_closed (Normal.axis i) 0 (Normal.axis_mirror i 0) x).trans ?_
  change (0 : ℤ) ≤ 2 * x i ↔ 0 ≤ x i
  omega

theorem bondPlane_closedSide (i : Fin 3) : (bondPlane i).closedSide = {x | 0 ≤ x i} := by
  ext x
  refine (halfMirror_closed (Normal.axis i) (-1) (Normal.axis_mirror i (-1)) x).trans ?_
  change (-1 : ℤ) ≤ 2 * x i ↔ 0 ≤ x i
  omega

theorem diagonalPlane_closedSide (i j : Fin 3) (hij : i ≠ j) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    (diagonalPlane i j hij ε hε).closedSide = {x | 0 ≤ x i + ε * x j} := by
  ext x
  exact halfMirror_closed (Normal.diag i j hij ε hε) 0 (Normal.diag_mirror i j hij ε hε 0) x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wall
end
