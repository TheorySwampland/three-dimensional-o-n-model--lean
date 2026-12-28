module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Convolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Face

/-! Translation of the whole magnetic table is exactly a third
lattice difference of its window potential, before applying a
single second-moment bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local

open Critical NonGaussian MeasureTheory Stress.Fixed
open Difference (delta step)
open Selection.Observation.Estimate renaming weight → testWeight
open QFTInfra.LatticeMaximalCorrelation renaming shift → move

variable {n M : ℕ} (D : Finset Site) (l : Fin n → Fin 2)
    (A : (Fin n → Site) → Site → ℝ)

def piece (y : Site) := polynomial D l (fun x => A x y)

theorem piece_support (h : ∀ x, ∀ y ∉ box M, A x y = 0) :
    ∀ y ∉ box M, piece D l A y = 0 := by
  intro y hy
  rw [piece, show (fun x => A x y) = 0 from funext (fun x => h x y hy), polynomial_zero]

def strainTable (M : ℕ) (i k : Fin 3) :=
  collect M (fun y => difference i (difference k (piece D l A y)))

theorem double_piece (i k : Fin 3) :
    back k (back i (piece D l A)) =
      piece D l (fun x => delta k (delta i (A x))) := by
  funext y σ
  simp only [back, piece, polynomial, delta, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun z _ => by ring

theorem strainTable_shift (h : ∀ x, ∀ y ∉ box M, A x y = 0)
    (i k : Fin 3) {u : Site} (hu : u ∈ box 1) :
    move u (strainTable D l A M i k) - strainTable D l A M i k =
      collect (M + 3) (piece D l (fun x y =>
        delta k (delta i (A x)) (y + u) - delta k (delta i (A x)) y)) := by
  have hs := piece_support D l A h
  rw [strainTable, collect_twice hs, collect_shift (back_support (back_support hs i) k) hu,
    double_piece]
  apply congrArg (collect (M + 3))
  funext y
  exact (polynomial_sub D l (fun x => delta k (delta i (A x)) (y + u))
    (fun x => delta k (delta i (A x)) y)).symm

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {f : Fin n → RealTest}
    {a : Spacing} {C B : ℝ} {u : Site}

theorem strainTable_bound (hν : IsFreeBoundaryState betaChi ν)
    (hc : Capacity ν f C) (h : ∀ x, ∀ y ∉ box M, A x y = 0)
    (i k : Fin 3) (hu : u ∈ box 1) (hB : 0 ≤ B)
    (hb : ∀ x y,
      |delta k (delta i (A x)) (y + u) - delta k (delta i (A x)) y| ≤
        B * |testWeight ν a f x|) :
    size ν (move u (strainTable D l A M i k) - strainTable D l A M i k) ≤
      (box (M + 3)).card * (C * B) := by
  let b (y : Site) (x : Fin n → Site) :=
    delta k (delta i (A x)) (y + u) - delta k (delta i (A x)) y
  rw [strainTable_shift D l A h i k hu]
  refine (size_sum (box (M + 3)) (fun y => move (-y) (polynomial D l (b y)))
    (fun y => continuous_move (polynomial_continuous D l (b y)) _)).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [Probe.size_move hν (polynomial_continuous D l (b y))]
  exact hc a D l (b y) B hB fun x => hb x y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local
end
