module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Ray.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Ray.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Pulse.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Pair
import Mathlib.Tactic.FinCases

/-! Taking the two magnetic leg derivatives and summing them is a smooth operation on Hilbert-valued functions of two point positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Dyad

open Critical QFTInfra.Foundation QFTInfra.CFT Filter
open Stress (Tensor magneticExtension)
open Stress.Geometry Stress.Insertion.Radial
open Stress.Multiple.Expansion (outerState outerState_pair)
open Selection.Letter.Packet.Field.Radial (System)
open Equator.Rigid (normalizedKernel)
open Ray (read jet)
open Pulse (shift_zero shift_smooth label)
open scoped Topology ContDiff RealInnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ t : ℝ} {m i : Fin 2}
    {k : ℕ} {x y z : Config 2 2} {p : Point 2}
variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)


variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u : Config 2 2 → H}

def slot (i : Fin 2) : Point 2 →L[ℝ] Config 2 2 :=
  ContinuousLinearMap.single ℝ (fun _ : Fin 2 => Point 2) i

def entry (i : Fin 2) (k : ℕ) (u : Config 2 2 → H) :=
  Ray.field (slot i (axis 0)) (slot i (axis 1)) k u

theorem entry_read (i : Fin 2) (k : ℕ) (hu : ContDiffAt ℝ ∞ u x) (w : H) :
    Ray.read (entry i k u x).1 (entry i k u x).2 w =
      jet (axis 0) (axis 1) k (fun p => (⟪u (Pulse.shift x i p),w⟫:ℂ)) 0 := by
  have hh : Ray.Change (slot i) (axis 0) (axis 1) (slot i (axis 0)) (slot i (axis 1)) 1 :=
    fun L => (one_mul _).symm
  have hs : ContDiffAt ℝ ∞ (fun z => (⟪u z,w⟫:ℂ)) (x + slot i 0) := by
    rw [map_zero,add_zero]
    exact Ray.smooth_inner hu w
  have he := hh.jet_eq k (x := 0) hs
  rw [map_zero,add_zero,one_pow,one_mul,← Ray.field_read _ _ _ hu] at he
  exact he.symm

def total (k : ℕ) (u : Config 2 2 → H) (x : Config 2 2) :=
  entry 0 k u x + entry 1 k u x

theorem total_smooth (k : ℕ) (hu : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (total k u) x :=
  (Ray.smooth_field _ _ k hu).add (Ray.smooth_field _ _ k hu)

theorem total_read (k : ℕ) (hu : ContDiffAt ℝ ∞ u x) (w : H) :
    Ray.read (total k u x).1 (total k u x).2 w =
      ∑ i : Fin 2, jet (axis 0) (axis 1) k (fun p => (⟪u (Pulse.shift x i p),w⟫:ℂ)) 0 := by
  rw [Fin.sum_univ_two,← entry_read 0 k hu,← entry_read 1 k hu]
  simp only [total,Prod.fst_add,Prod.snd_add,Ray.read,inner_add_left,Complex.ofReal_add]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Dyad
end
