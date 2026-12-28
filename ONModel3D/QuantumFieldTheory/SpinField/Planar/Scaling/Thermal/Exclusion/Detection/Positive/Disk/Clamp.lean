module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Cells

/-! Test the projections directly on the physical plane, including
both outputs of the same signed operator. The collar expansion
preserves all of these distances. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Split

open Cross.Plane (State)
open ContinuousLinearMap (adjoint)

section Single

variable {S : Mask h} {J : Type} [Fintype J]

def actual (hh : 1 ≤ h) (Y : Operator S) := (extension hh).act (inside Y)

theorem actual_ae (hh : 1 ≤ h) (Y : Operator S) (v : State) :
    ⇑(rim S hh (actual hh Y v)) =ᵐ[law S] fun p => Y.op p.2 (rim S hh v p) :=
  pull_ae hh Y v

theorem actual_dual (hh : 1 ≤ h) (Y : Operator S) :
    actual hh Y.dual = adjoint (actual hh Y) := by
  unfold actual
  rw [← pull,← pull]
  exact (enlarge Y).dual_pull (rim S hh)

def Close (hh : 1 ≤ h) (c : Cells S J) (Y : Operator S) (v : State) (ε : ℝ) : Prop :=
  let P := actual hh c.projection
  let A := actual hh Y
  dist (P v) v ≤ ε ∧ dist (P (A v)) (A v) ≤ ε ∧ dist (P (adjoint A v)) (adjoint A v) ≤ ε

theorem transfer (hh : 1 ≤ h) (c : Cells S J) (Y : Operator S) (v : State) (ε : ℝ)
    (he : Close hh c Y v ε) :
    let P := (expand c).projection.operator
    let x := rim S hh v
    let A := (enlarge Y).operator
    dist (P x) x ≤ ε ∧ dist (P (A x)) (A x) ≤ ε ∧ dist (P (adjoint A x)) (adjoint A x) ≤ ε := by
  dsimp only
  rw [← Fiberwise.dual_operator]
  let R := rim S hh
  let P := (enlarge c.projection).operator
  let A := (enlarge Y).operator
  let B := (enlarge Y.dual).operator
  change dist (P (R v)) (R v) ≤ ε ∧ dist (P (A (R v))) (A (R v)) ≤ ε ∧
    dist (P (B (R v))) (B (R v)) ≤ ε
  have ht (Z : Operator S) (x : State) :
      (enlarge Z).operator (rim S hh x) = rim S hh (actual hh Z x) := intertwine hh Z x
  simp only [P,R,A,B,ht,actual_dual,LinearIsometry.dist_map]
  exact he

end Single

variable {ι : Type*} {l : Filter ι} {d : ι → ℕ} {S : ∀ i, Mask (d i)}
  {hd : ∀ i, 1 ≤ d i} {Y : ∀ i, Operator (S i)} {v : ℕ → ι → State} {w : ι → State}

def Approximates (l : Filter ι) (hd : ∀ i, 1 ≤ d i) (Y : ∀ i, Operator (S i))
    (v : ℕ → ι → State) (w : ι → State) : Prop :=
  ∀ n : ℕ, ∀ ε > (0:ℝ), ∃ (m : ℕ) (c : ∀ i, Cells (S i) (Fin m)),
    Collar.Tested l (fun i => expand (c i)) (fun i => enlarge (Y i))
      (fun i => rim (S i) (hd i) (w i)) ∧
    (∀ᶠ i in l, Nonnegative (c i)) ∧
    ∀ k < n, ∀ᶠ i in l, Close (hd i) (c i) (Y i) (v k i) ε

theorem clamp (ha : Approximates l hd Y v w) :
    Collar.Clamp l (fun i => extension (hd i)) (fun i => enlarge (Y i))
      (fun i => rim (S i) (hd i)) v (fun i => rim (S i) (hd i) (w i)) := by
  intro n ε hε
  obtain ⟨m,c,ht,hp,hc⟩ := ha n ε hε
  exact ⟨m,fun i => expand (c i),ht,.of_forall fun i => corrected_local (hd i) (c i) (Y i),
    hp.mono fun i hi => base_nonneg (hd i) hi,
    fun k hk => (hc k hk).mono fun i hi => transfer (hd i) _ _ _ _ hi⟩

end Split

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
