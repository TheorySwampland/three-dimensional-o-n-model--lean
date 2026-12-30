module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Assembly.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Block.Insertion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Algebra
import Mathlib.Tactic.Choose

/-! Finite sums of spin insertions yield the matrix insertion,
including a reflected contraction across any separated mirror. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Assembly

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open CenterPlane
open Stiffness.Markov (level lower upper mirror reindex)
open scoped ComplexConjugate ComplexInnerProductSpace

open Equator.Plane (Bit block mem_block place)
open Equator.Plane.Bridge (Row area)
open Recovery.Plane.Sheet.Mirror (Gate gate reflection half)
open Recovery.Plane.Sheet.Mirror.Time (Bounded readLp readLp_ae project bounded_memLp)
open Recovery.Plane.Sheet.Mirror.Assembly (Entry pairIndex pairGate pairMatrix pair_entry)
open Recovery.Plane.Sheet.Mirror.Support (separated_lower separated_upper norm_conjugateMatrix
  reflected reflectGate conjugateMatrix)
open UniqueCFT.Entropy
open Time (Inserts)
open scoped Matrix.Norms.L2Operator

variable {s : Finset Bit}

variable {I : Type} [Fintype I]

attribute [local irreducible] Edge.digit

section

variable {β : Band}

variable {A : I → Whole β →L[ℂ] Whole β} (c : I → ℂ) (Q : ∀ i, Time.Block β (A i))

def sumValue (σ : Config) : ℂ := ∑ i, c i * (Q i).value σ

theorem sum_bounded : Bounded (sumValue c Q) := by
  choose C hC using fun i => (Q i).bounded
  refine ⟨∑ i, ‖c i‖ * C i,fun σ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC i σ) (norm_nonneg _)

theorem sum_inserts : Inserts β (sumValue c Q) (∑ i, c i • A i) := by
  intro U V hU hV bU bV
  have hs : Bounded (fun σ => star (U σ)) := by
    obtain ⟨C,hC⟩ := bU
    exact ⟨C,fun σ => (norm_star _).trans_le (hC σ)⟩
  have hi (i : I) : Integrable (fun σ => c i * (star (U σ) * (Q i).value σ * V σ)) (XY.freeState β).toMeasure := by
    have hm := ((Complex.continuous_conj.measurable.comp (hU.mono (observed_le 2 _) le_rfl)).mul
      ((Q i).measurable.mono (observed_le 2 _) le_rfl)).mul (hV.mono (observed_le 2 _) le_rfl)
    exact ((bounded_memLp (XY.freeState β) hm ((hs.mul (Q i).bounded).mul bV)).integrable one_le_two).const_mul _
  have he (σ : Config) : star (U σ) * sumValue c Q σ * V σ =
      ∑ i, c i * (star (U σ) * (Q i).value σ * V σ) := by
    rw [sumValue,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_left_comm (star (U σ)),mul_assoc]
  simp only [he,sum_apply,_root_.smul_apply,inner_sum]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul,(Q i).inserts U V hU hV bU bV]
  exact (inner_smul_right (project (readLp (XY.freeState β) U hU bU))
    (A i (project (readLp (XY.freeState β) V hV bV))) (c i)).symm

def sumBlock : Time.Block β (∑ i, c i • A i) where
  value := sumValue c Q
  bounded := sum_bounded c Q
  measurable := Finset.measurable_sum _ fun i _ => ((Q i).measurable).const_mul _
  inserts := sum_inserts c Q

end

variable (β : Band)

set_option maxHeartbeats 1000000 in
def unitBlock {x y : Row s} (B : Gate x y) :
    Time.Block β (Edge.digit β _ (Matrix.single x y 1)) where
  value := Block.value β B
  measurable := Support.value_time β B
  bounded := Block.value_bound β B
  inserts := Block.inserts β B (T := Edge.digit β s (Matrix.single x y 1))
    (Edge.digit_strong β s (Matrix.single x y 1))

def expansionOp (M : Matrix (Row s) (Row s) ℂ) (e : I ≃ Entry s) :
    Whole β →L[ℂ] Whole β :=
  ∑ i : I, M (e i).1 (e i).2 • Edge.digit β _ (Matrix.single (e i).1 (e i).2 1)

theorem expansionOp_eq (M : Matrix (Row s) (Row s) ℂ) (e : I ≃ Entry s) :
    expansionOp β M e = ∑ x, ∑ y, M x y • Edge.digit β _ (Matrix.single x y 1) := by
  unfold expansionOp
  rw [e.sum_comp (fun p : Entry s => M p.1 p.2 • Edge.digit β _ (Matrix.single p.1 p.2 1)),
    Fintype.sum_prod_type]

def packet (M : Matrix (Row s) (Row s) ℂ) (e : I ≃ Entry s)
    (G : ∀ i, Gate (e i).1 (e i).2) : Time.Block β (expansionOp β M e) :=
  sumBlock (fun i => M (e i).1 (e i).2) (fun i => unitBlock β (G i))

theorem packet_value (M : Matrix (Row s) (Row s) ℂ) (e : I ≃ Entry s)
    (G : ∀ i, Gate (e i).1 (e i).2) :
    (packet β M e G).value = expansion β M e G := rfl

variable (M : Matrix (Row s) (Row s) ℂ)

def matrixBlock (e : I ≃ Entry s) (G : ∀ i, Gate (e i).1 (e i).2) :
    Time.Block β (Edge.digit β _ M) where
  value := expansion β M e G
  measurable := (packet β M e G).measurable
  bounded := (packet β M e G).bounded
  inserts := by
    rw [Edge.digit_sum β M,← expansionOp_eq β M e]
    exact (packet β M e G).inserts

def ordinary : Time.Block β (Edge.digit β _ M) :=
  matrixBlock β M (Equiv.refl (Entry s)) (fun p => gate p.1 p.2)

variable {j : Fin 3} {m : ℤ}

theorem reflected_bound (hM : ‖M‖ ≤ 1)
    (hs : Disjoint (neighborhood (area s)) (area (Recovery.Plane.Sheet.Mirror.Support.flip j m s))) :
    ‖Edge.digit β _ (pairMatrix hs M)‖ ≤ 1 := by
  rw [pairMatrix,Edge.digit_join]
  let N := conjugateMatrix (reflected j m s) M
  have hn : ‖Edge.digit β _ N‖ ≤ 1 := (Edge.digit_bound β _ N).trans
    ((norm_conjugateMatrix _ M).trans_le hM)
  calc
    _ ≤ ‖Edge.digit β _ M‖ * ‖Edge.digit β _ N‖ := norm_mul_le (Edge.digit β _ M) (Edge.digit β _ N)
    _ ≤ ‖Edge.digit β _ N‖ := mul_le_of_le_one_left (norm_nonneg (Edge.digit β _ N))
      ((Edge.digit_bound β _ M).trans hM)
    _ ≤ 1 := hn

/-- A genuine angular contraction with room for one spatial lattice
step admits a reflected spin block of norm at most one. -/
def tested (hM : ‖M‖ ≤ 1) (b : Bool) (hj : j ≠ 0) (m : ℤ)
    (h : ∀ u ∈ area s, if b then m+1 ≤ u j else u j ≤ m-1) :
    Time.Tested β b j m (Edge.digit β _ M) where
  toBlock := ordinary β M
  side := kernel_side β M b j m h
  reflected := by
    have hs : Disjoint (neighborhood (area s)) (area (Recovery.Plane.Sheet.Mirror.Support.flip j m s)) := by
      cases b
      · exact separated_lower hj m s h
      exact separated_upper hj m s h
    exact ⟨_,reflected_bound β M hM hs,
      matrixBlock β _ (pairIndex hs) (pairGate hs hj),expansion_square β hs hj M⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Assembly
end
