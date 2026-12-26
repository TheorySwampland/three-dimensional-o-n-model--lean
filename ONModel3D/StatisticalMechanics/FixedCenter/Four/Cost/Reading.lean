module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost.Model

/-! The five observables remain nonnegative and continuous on the
sampled record, with the same Gaussian mixture as on the full record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost

open Finset MeasureTheory LeeYang PhaseDiagram Moderate
open Chance (selected both force vacant)
open scoped Classical

variable {T : Type} [Fintype T] [DecidableEq T]
  {N : ℕ+} {a b : Fin N}

variable {c d : Fin N} {H : Space N T → ℝ} {β h s t L p M C : ℝ}

omit [Fintype T] [DecidableEq T] in
theorem continuous_diagTest (b : Fin N) (i k : T) : Continuous (diagTest b i k) := by
  unfold diagTest
  fun_prop

omit [Fintype T] [DecidableEq T] in
theorem continuous_pairTest (b d : Fin N) (i j k : T) : Continuous (pairTest b d i j k) := by
  unfold pairTest
  fun_prop

namespace Model

variable {hab : a ≠ b} (g : Model hab H h)
include g

theorem continuous_mag (S : Finset (Vertex T)) (i : T) :
    Continuous (mag hab H S i) :=
  Record.continuous_look hab (S := S) (F := fun η : Space N T => (η (.inr i)).val a) g.cont (by fun_prop)

theorem continuous_harmonic (S : Finset (Vertex T)) (i : T) :
    Continuous (harmonic hab H S i) :=
  Record.continuous_look hab (S := S) (F := fun η : Space N T => (η (.inr i)).val a ^ 2 - (η (.inr i)).val b ^ 2) g.cont (by fun_prop)

theorem continuous_plane (S : Finset (Vertex T)) (i j : T) :
    Continuous (plane hab H S i j) :=
  Record.continuous_look hab (S := S) (F := fun η : Space N T => (η (.inr i)).val a * (η (.inr j)).val a -
      (η (.inr i)).val b * (η (.inr j)).val b) g.cont (by fun_prop)

theorem continuous_triple (S : Finset (Vertex T)) (i j : T) :
    Continuous (triple hab H S i j) :=
  Record.continuous_look hab (S := S) (F := fun η : Space N T => (η (.inr i)).val a * (η (.inr i)).val b * (η (.inr j)).val b) g.cont (by fun_prop)

theorem continuous_kernel (S : Finset (Vertex T)) (i j : T) :
    Continuous (kernel hab H S i j) :=
  Record.continuous_look hab (S := S) (F := diagTest b i j) g.cont (continuous_diagTest _ _ _)

variable (hca : c ≠ a) (hcb : c ≠ b)
include hca hcb

theorem refines_mag (i : T) :
    Price.Refines (Record.law H) (signal c) (mag hab H univ i)
      (fun ω => mag hab H (chosen ω) i) :=
  refine_look hab g.cont hca hcb (F := fun η : Space N T => (η (.inr i)).val a) (by fun_prop)
    (g.mag_nonneg i)

theorem refines_harmonic (i : T) :
    Price.Refines (Record.law H) (signal c) (harmonic hab H univ i)
      (fun ω => harmonic hab H (chosen ω) i) :=
  refine_look hab g.cont hca hcb (F := fun η : Space N T => (η (.inr i)).val a ^ 2 - (η (.inr i)).val b ^ 2) (by fun_prop)
    (g.harmonic_nonneg i)

theorem refines_plane (i j : T) :
    Price.Refines (Record.law H) (signal c) (plane hab H univ i j)
      (fun ω => plane hab H (chosen ω) i j) :=
  refine_look hab g.cont hca hcb (F := fun η : Space N T => (η (.inr i)).val a * (η (.inr j)).val a -
      (η (.inr i)).val b * (η (.inr j)).val b) (by fun_prop)
    (g.plane_nonneg i j)

theorem refines_triple (i j : T) :
    Price.Refines (Record.law H) (signal c) (triple hab H univ i j)
      (fun ω => triple hab H (chosen ω) i j) :=
  refine_look hab g.cont hca hcb (F := fun η : Space N T => (η (.inr i)).val a * (η (.inr i)).val b * (η (.inr j)).val b) (by fun_prop)
    (g.triple_nonneg i j)

theorem refines_kernel (i j : T) :
    Price.Refines (Record.law H) (signal c) (kernel hab H univ i j)
      (fun ω => kernel hab H (chosen ω) i j) :=
  refine_look hab g.cont hca hcb (F := diagTest b i j) (continuous_diagTest _ _ _)
    (g.kernel_nonneg i j)

end Model

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost
end
