module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet.Pair

/-! The two raw signs are conditionally independent given the original spins at every positive reference spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.WallGate.Door (predict predict_depends predict_continuous)
open Equator.Window.Ramp.Budget.Plan.Scale (State leg leg_pos Growth)
open Selection.Observation.Estimate
open Magnetic.Word.Cube (Good)
open scoped Classical Topology
variable {ν : State} {M C B α b K U : ℝ} {r N s l d k : ℕ} {X Y : Observable}

open Survey (axis)
open StatisticalMechanics (shift)
open Real
open Meet.Marker (Second word)
open Meet.Calibration (Ratio)
variable {x : Site} {D : ℕ} {η u : ℝ} {F G : Observable}

open Reference Finset
open Survey (Index shell referenceMass centerMark sites included)
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open Meet.Mixing.Private (observe array)
open Chain.Scale.Report.Gain.Carrier (reader)
open Recovery.Letter.Restart (Repeated)
open UniqueCFT.Report (Law Reads)

variable {A : Type} [Fintype A] {L m g H : ℕ}
    (P : Recovery.Letter.Sensor A 0 L) (f : Fin 2 → A → ℝ)
    {V : Finset Site}

theorem private_sign (u : ↥V) (σ : SpinConfiguration 2) :
    observe (reader P) V (fun v => f 0 (v u)) σ =
      (P.read σ u.val).mean (f 0) := by
  let q := fun j : ↥V => if j = u then f 0 else fun _ : A => (1:ℝ)
  have he (v : ↥V → A) : f 0 (v u) = ∏ j, q j (v j) := by
    rw [Fintype.prod_eq_single u (fun j h => by simp [q,h]),show q u = f 0 from ite_eq_left rfl]
  refine (congrArg (array (reader P) V σ).mean (funext he)).trans ?_
  rw [array,Law.array_factor,Fintype.prod_eq_single u (fun j h => by simp [q,h])]
  change (P.read σ u.val).mean (q u) = _
  rw [show q u = f 0 from ite_eq_left rfl]

theorem scaled_axis (L d : ℕ) : center 0 L (axis d) = axis (d*width L) := by
  funext i
  by_cases hi : i = 0
  · subst i
    simp [center,axis,mul_comm]
  simp [center,axis,hi]

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {K : Channel (width m) A} (w : List Signal.Mark) (i : Index w)

local notation "S" => sites K (shell m g H) w

theorem mass (hr : Repeated L P.read) (hd : 0 < (w.get i).2.1) (ν : State) :
    referenceMass (K := K) (g := g) (H := H) f w ((reader P).draw ν) i =
      pair ν (centerMark P f 0) (centerMark P f 0) ((w.get i).2.1 * width L) := by
  let u : ↥S := ⟨0,included K _ w i (by simp [Survey.support])⟩
  let v : ↥S := ⟨axis (w.get i).2.1,included K _ w i (by simp [Survey.support])⟩
  have hne : u ≠ v := by
    intro h
    have he : (0:Site) = axis (w.get i).2.1 := congrArg Subtype.val h
    have hh := congrArg (fun x : Site => ‖x‖) he
    simp only [norm_zero,norm_axis] at hh
    exact (Nat.cast_pos.mpr hd : (0:ℝ) < (w.get i).2.1).ne hh
  have h₁ : Reads {u} (fun y : ↥S → A => f 0 (y u)) :=
    fun _ _ he => congrArg (f 0) (he u (mem_singleton_self _))
  have h₂ : Reads {v} (fun y : ↥S → A => f 0 (y v)) :=
    fun _ _ he => congrArg (f 0) (he v (mem_singleton_self _))
  rw [referenceMass,← Meet.Mixing.Private.integral,pair]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have he := Law.array_disjoint h₁ h₂ (disjoint_singleton.mpr hne)
    (fun j : ↥S => (reader P).read σ j.val)
  refine he.trans ?_
  refine (congrArg₂ (· * ·) (private_sign P f u σ) (private_sign P f v σ)).trans ?_
  change _ * (P.read σ (axis (w.get i).2.1)).mean _ = _
  rw [hr σ (axis _),scaled_axis]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet
end
