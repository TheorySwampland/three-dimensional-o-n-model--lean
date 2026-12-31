module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Flux.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Point.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Flux.Polar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The antisymmetric first moment of the defect equals
the rotational surface traction. Symmetry cancels the
bulk tensor term exactly on the lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Selection.Observation.Estimate.Discrete (Raw vector tensor diff)
open Selection.Speed (spacing)
open QFTInfra.LatticeMaximalCorrelation (shift)
open QFTInfra.Foundation (Point)
open Insertion (Frame Entries Rate Edge SensorWall)
open Rigid.Special.WallFilter
open Rigid.Special.WallFilter.Lattice (pair)
open Rigid.Special.Source.Flux (position_cubic clip_cubic sites_add)
open Mesh.Grid.Cube (sites direction_unit)
open Selection.Observation.Estimate.Single (spin gain)
open Equator.Window.Ramp.Budget.Plan.Scale (State leg leg_pos)
open Real (exp)

variable {F : Frame} {ν : State} {u P K H L α C : ℝ} {U : Raw}
    {i j : Fin 3} {X : Observable}

def row (F : Frame) (i j l : Fin 3) (z : Site) := if l = j then F.position z i else 0

def angular (F : Frame) (i j l : Fin 3) (z : Site) := row F i j l z - row F j i l z

def moment (F : Frame) (u : ℝ) (i j : Fin 3) :=
  pair (F.extent u) (fun z => F.clip u z * F.position z i) (F.defect j)

def rotation (F : Frame) (u : ℝ) (i j : Fin 3) := moment F u j i - moment F u i j

def surface (F : Frame) (u : ℝ) (U : Raw) (v : Fin 3 → Site → ℝ) :=
  Count.traction (spacing F.t) (F.extent u) (F.clip u) v
    (Count.corrected (spacing F.t) U F.A)

theorem row_balance (hu : 0 < u) (hV : F.V = vector (spacing F.t) U) (i j : Fin 3) :
    surface F u U (row F i j) =
      -moment F u i j - pair (F.extent u+1) (F.clip u) (Count.corrected (spacing F.t) U F.A i j) := by
  have hr : (spacing F.t).val⁻¹ = exp F.t := by simp [spacing,Real.exp_neg]
  rw [surface,Count.balance _ (F.clip_cut hu).support,Count.corrected_divergence,hr,← hV]
  refine congrArg₂ (· - ·) (congrArg Neg.neg ?_) ?_
  · rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp only [row,ite_true]
      rfl
    intro l _ hl
    simp [row,hl,pair]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · have h₁ : row F i j j = Count.dilation (spacing F.t).val⁻¹ i := by
      rw [hr]
      funext a
      rw [row,ite_eq_left rfl]
      rfl
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp only [h₁,Count.diff_dilation,ite_true,mul_one]
    intro l _ hl
    simp [h₁,Count.diff_dilation,hl,pair]
  intro l _ hl
  simp [diff,row,hl,pair]

theorem surface_sub (F : Frame) (u : ℝ) (U : Raw) (v w : Fin 3 → Site → ℝ) :
    surface F u U (v-w) = surface F u U v - surface F u U w := by
  have he (k l : Fin 3) (a : Site) :
      Count.commutator (spacing F.t) k (F.clip u) ((v-w) l) a =
      Count.commutator (spacing F.t) k (F.clip u) (v l) a -
      Count.commutator (spacing F.t) k (F.clip u) (w l) a := by
    simp only [Count.commutator,diff,Pi.sub_apply]
    ring
  simp only [surface,Count.traction,pair,he,sub_smul,Finset.sum_sub_distrib]

theorem rotation_balance (hu : 0 < u) (hV : F.V = vector (spacing F.t) U)
    (hs : ∀ σ, (U σ).IsSymm) (i j : Fin 3) :
    surface F u U (angular F i j) = rotation F u i j := by
  have he : Count.corrected (spacing F.t) U F.A i j =
      Count.corrected (spacing F.t) U F.A j i := by
    funext σ
    simp only [Count.corrected,tensor,Pi.add_apply,Pi.smul_apply,eq_comm (a := i) (b := j),
      (hs σ).apply i j]
  change surface F u U (row F i j - row F j i) = _
  rw [surface_sub,row_balance hu hV,row_balance hu hV,he,rotation]
  abel

theorem angular_bound (F : Frame) (hu : 0 < u) (i j l : Fin 3) (z : Site)
    (hz : ‖z‖ ≤ 33*(u*exp F.t)) : |angular F i j l z| ≤ 66*u := by
  have hp : ‖F.position z‖ ≤ 33*u := by
    rw [Frame.position_norm,div_le_iff₀ (Real.exp_pos _),mul_assoc]
    exact hz
  have hb (i j) : |row F i j l z| ≤ 33*u := by
    rw [row]
    split
    · exact (Real.norm_eq_abs _ ▸ norm_le_pi_norm (F.position z) i).trans hp
    rw [abs_zero]
    positivity
  exact (abs_sub ..).trans ((add_le_add (hb i j) (hb j i)).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
