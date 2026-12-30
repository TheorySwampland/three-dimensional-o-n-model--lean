module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Block
import Mathlib.Tactic.Ring

/-! Transport mirror and remote estimates on an initial magnetic reading
to the selected stationary letter law. The multiplicative and additive
bounds remain uniform over all depths. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open Filter MeasureTheory Reference Carrier Reflect.Readout
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Topology

theorem scale_pole (b l : ℕ) : b • pole l = pole (b*l) := by
  funext i
  by_cases hi : i = 2
  · subst i
    simp only [Pi.smul_apply,pole,Pi.single_eq_same,nsmul_eq_mul,Nat.cast_mul]
    ring
  simp [pole,hi]

variable {A : Type} [Fintype A] [MeasurableSpace A]
    [Nonempty A] {m : ℕ} {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A}
    {p : Letters A} {d c J : ℝ}

theorem reflected_push [MeasurableSingletonClass A] (hp : Reflected p β) (hc : Meet.Mixing.Interior K) (hk : Tier.Respects β K) :
    Reflected (K.push p) β := by
  intro r l f hf hl hs
  have hu := (support K hf).extend (inside hc (width_pos _) r)
  have hrl : width m * (r+1)-1 < width m * l :=
    (Nat.sub_lt (Nat.mul_pos (width_pos _) (Nat.succ_pos r)) (by decide : 0 < 1)).trans_le
      (Nat.mul_le_mul_left _ hl)
  have he : value K.sensor (paired l f) = paired (width m*l) (value K.sensor f) := by
    rw [paired,value_mul K.sensor hf (hf.shift _) (pole_separate hl),
      shift K hf,scale_pole]
    rfl
  unfold paired at he
  rw [Channel.push,paired,← value_mean K.sensor hf,
    ← value_mean K.sensor (hf.mul (hf.shift (pole l))),he]
  exact hp hu hrl (carry hk hf hs)

variable [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A]
    {U : Reader A} {G : Source} {w : Table A} {μ : FieldLaw 2}

theorem reflected (h : Realization K U G w μ p) (hc : Meet.Mixing.Interior K)
    (hk : Tier.Respects β K) (hp : Reflected (U.sensor.draw μ) β) :
    Reflected p β := by
  refine reflected_limit h.sample (.of_forall fun n => ?_)
  induction n with
  | zero => exact hp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact reflected_push ih hc hk

theorem separated (h : Realization K U G w μ p) (hc : Meet.Mixing.Interior K)
    (hp : Separated (U.sensor.draw μ) d c J) :
    Separated p d c J := by
  refine separated_limit h.sample (.of_forall fun n => ?_)
  induction n with
  | zero => exact hp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact separated_push ih hc (width_pos _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
