module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Rotation.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Turn.Measure
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Prediction
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WallGeometry
import ONModel3D.StatisticalMechanics.PhaseDiagram.Torus
import Mathlib.Tactic.FinCases

/-! The turned version of an arbitrary table can be used with
the same prediction price on any mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Opening

open Filter MeasureTheory StatisticalMechanics NonGaussian Critical Metric
open Planar.Stress (position direction)
open Planar.Stress.Fixed (prediction_signedPermutation prediction Observable IsBoundedObservable)
open Axis.Purity.Insert (Location)
open Axis.Purity.Insert.Rotation (turn turned)
open Selection.Network.Mobius (Table)
open Selection.Network.Mobius.Table
open Selection.Network.Eliminate.Origin
open Stiffness.Markov (reindex)
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open OrderedPhase.Wall
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {hν : IsFreeBoundaryState betaChi ν}
    {ρ M : ℝ} {T : Table}

def undo (x : Location) : Location := ![x 2,x 1,-x 0]

theorem undo_turn (x : Location) : undo (turn x) = x := by
  funext i
  fin_cases i <;> simp [undo,turn]

theorem continuous_undo : Continuous undo := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [undo] <;> fun_prop

theorem turned_ball (hρ : 0 < ρ) (hT : T ∈ Clean (ball 0 ρ)) :
    turned T ∈ Clean (ball 0 ρ) := by
  have hi : Function.Injective turn := Function.LeftInverse.injective (g := undo) undo_turn
  refine clean_mono ?_ (clean_push (fun _ => 1) hi.injOn hT)
  rintro _ ⟨x,hx,rfl⟩
  rw [mem_ball_zero_iff,pi_norm_lt_iff hρ] at hx ⊢
  intro i
  fin_cases i
  · exact (norm_neg (x 2)).trans_lt (hx 2)
  · exact hx 1
  · exact hx 0

def rotated (m : Mesh ν F p Q ρ) : Mesh ν F p Q ρ where
  spacing := m.spacing
  radius := m.radius
  site i x := (Outside.turn 0).symm (m.site i (turn x))
  vanishing := m.vanishing
  law := m.law
  scale := m.scale
  tracks x _ := by
    have h := (continuous_undo.tendsto _).comp (m.tracks (turn x) (Set.mem_univ _))
    rw [undo_turn] at h
    refine h.congr fun i => ?_
    funext j
    fin_cases j <;> simp [position,undo,Outside.turn_symm_apply]

theorem turn_price (X : Observable) (q : ℕ) :
    prediction (X ∘ reindex (Outside.turn 0)) q = prediction X q := by
  let ε : Fin 3 → Bool := fun i => decide (i ≠ 0)
  have he : signedPermutation (Equiv.swap 0 2) (direction ∘ ε) = ⇑(Outside.turn 0) := by
    funext x i
    fin_cases i <;> simp [signedPermutation,Equiv.swap_apply_def,Outside.turn_apply,direction,ε]
  have h := prediction_signedPermutation X q (Equiv.swap 0 2) ε
  rw [he] at h
  exact h

theorem turned_price (h : Priced hν F p Q T ρ M) : Priced hν F p Q (turned T) ρ M := by
  intro m ε he
  filter_upwards [h (rotated m) ε he] with i hi
  have hread : m.read hν (turned T) i = (rotated m).read hν T i ∘ reindex (Outside.turn 0) := by
    funext σ
    rw [Mesh.read,turned,sample_push,Function.comp_apply,Mesh.read]
    change sample _ (m.site i ∘ turn) T σ = sample _ (⇑(Outside.turn 0) ∘ (rotated m).site i) T σ
    refine congrArg (fun π => sample (Equator.Rigid.axialUnit hν (m.spacing i)).val π T σ) ?_
    funext x
    exact ((Outside.turn 0).apply_symm_apply _).symm
  rw [hread,turn_price]
  exact hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Opening
end
