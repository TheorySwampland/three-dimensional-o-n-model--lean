module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Step.Prediction
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Regular.Step
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Input
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer.Mirror

/-! A lattice difference moves only its own insertion. In particular
a mixed second difference never differentiates a moving wall kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Step

open Synchronous PhaseDiagram Direction Determinant Filter
open Regular (delta PairTable TripleTable)
open QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement (differences step)
open Line (moveBy moveBy_add)

/-- A normalized real component at the origin. -/
def spin (a : ℝ) (k : Fin 2) : Reading := ⟨fun σ => (σ 0).val k / a, by fun_prop⟩

def difference (I : List (Fin 3)) (X : Reading) : Reading :=
  ⟨differences I X, Transfer.continuous_differences X.continuous I⟩

theorem difference_nil (X : Reading) : difference [] X = X := rfl

theorem move_difference (I : List (Fin 3)) (d : Fin 3) (X : Reading) (x : Site) :
    moveBy x (difference (d::I) X) =
      moveBy (x + Pi.single d 1) (difference I X) - moveBy x (difference I X) := by
  rw [moveBy_add]
  rfl

def pair (L : Test) (a : ℝ) (I J : List (Fin 3)) (x z : Site) : ℝ :=
  ∑ k, L (moveBy x (difference I (spin a k)) * moveBy z (difference J (spin a k)))

def triple (L : Test) (X : Reading) (a : ℝ) (G I J : List (Fin 3)) (y x z : Site) : ℝ :=
  ∑ k, L (moveBy y (difference G X) *
    (moveBy x (difference I (spin a k)) * moveBy z (difference J (spin a k))))

variable (L : Test) (X : Reading) (a : ℝ) (G I J : List (Fin 3)) (y x z : Site) (d : Fin 3)

theorem pair_left :
    delta d (fun t => pair L a I J t z) x = pair L a (d::I) J x z := by
  simp only [delta, pair, move_difference, sub_mul, map_sub, Finset.sum_sub_distrib]

theorem pair_right : delta d (pair L a I J x) z = pair L a I (d::J) x z := by
  simp only [delta, pair, move_difference, mul_sub, map_sub, Finset.sum_sub_distrib]

theorem triple_first :
    delta d (fun t => triple L X a G I J t x z) y = triple L X a (d::G) I J y x z := by
  simp only [delta, triple, move_difference, sub_mul, map_sub, Finset.sum_sub_distrib]

theorem triple_left :
    delta d (fun t => triple L X a G I J y t z) x = triple L X a G (d::I) J y x z := by
  simp only [delta, triple, move_difference, sub_mul, mul_sub, map_sub, Finset.sum_sub_distrib]

theorem triple_right :
    delta d (triple L X a G I J y x) z = triple L X a G I (d::J) y x z := by
  simp only [delta, triple, move_difference, mul_sub, map_sub, Finset.sum_sub_distrib]

theorem spin_move (F : Frame) (u : Point) (k : Fin 2) :
    moveBy (F.site u) (spin F.a k) = magnetic F u k := by
  ext σ
  simp [Line.moveBy_apply,spin,magnetic,shift]

theorem read_pair (F : Frame) (u v : Point) :
    L (F.W u v) = pair L F.a [] [] (F.site u) (F.site v) := by
  rw [← magnetic_sum]
  simp only [map_sum,pair,difference_nil,spin_move]

theorem read_triple (F : Frame) (t u v : Point) (ht : F.X t = moveBy (F.site t) X) :
    L (F.X t * F.W u v) = triple L X F.a [] [] [] (F.site t) (F.site u) (F.site v) := by
  rw [ht,← magnetic_sum,Finset.mul_sum]
  simp only [map_sum,triple,difference_nil,spin_move]

theorem represents {β : ℝ} {F : ℕ → Frame} {R b : ℕ → ℕ} {U : ℕ → Reading}
    (hs : Scale β F R) (hu : Shifted F R b U) :
    Regular.Represents β F R
      (fun i => pair (E (XY.freeState β)) (F i).a [] [])
      (fun i => pair (functional (F i) β) (F i).a [] [])
      (fun i => triple (E (XY.freeState β)) (U i) (F i).a [] [] [])
      (fun i => triple (functional (F i) β) (U i) (F i).a [] [] []) := by
  filter_upwards [hs.sites,hu.move] with i hs' hu'
  rw [← hs'] at hu' ⊢
  exact ⟨read_pair (E (XY.freeState β)) _, read_pair (functional (F i) β) _,
    fun t u v => read_triple (E (XY.freeState β)) _ _ t u v (hu' _),
    fun t u v => read_triple (functional (F i) β) _ _ t u v (hu' _)⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Step
end
