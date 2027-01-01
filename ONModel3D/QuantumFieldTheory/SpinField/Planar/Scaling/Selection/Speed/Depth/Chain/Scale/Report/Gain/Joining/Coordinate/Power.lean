module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Varies
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal.Advance

/-! A stationary law at the physical base can inherit all the rough
orbit estimates by first keeping the number of iterations fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate

open Filter Finset MeasureTheory Reference
open Meet.Reading (Hilbert)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Carrier.Contact (Words Follows)
open Spectrum (Base Admitted)
open Joining.Lifting (Frame)
open scoped Classical Topology Ring

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m n N k a : ℕ} {q : Letters A} {L : Channel (width m) A}
    {β : Group3 →* Equiv.Perm A} {x : Base β L q}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {C H c d e : ℝ}
    {I : Type} {l : Filter I} {p : I → Letters A} {y : ∀ i, Base β L (p i)}
    {M : ℕ → Hilbert q →ₗ[ℝ] F} {R : ∀ i, ℕ → Hilbert (p i) →ₗ[ℝ] F}

open Carrier.Tier (Slim)
open Carrier.Balance (FixedOn NormLE slim_lower)
open Real (exp log)

variable [Nonempty A] {f : Frame x F} {g : ∀ i, Frame (y i) F}

theorem powers_follow [l.NeBot] (hp : Words l p q) (hk : 2 ≤ k) (hc : 0 < c)
    (hs : ∀ i, (g i).Crude k c C e)
    (ha : ∀ z, Follows l p q (fun i => (g i).seed z) (f.seed z)) (z : F) (n : ℕ) :
    Follows l p q (fun i => ((y i).step^n) ((g i).seed z)) ((x.step^n) (f.seed z)) := by
  induction n with
  | zero => simpa using ha z
  | succ n ih =>
    simp only [pow_succ',mul_apply_eq_comp]
    let B := C*exp (e*((n+1:ℕ):ℝ))*‖z‖
    refine Carrier.Spin.Signal.follows_step hp hp (fun i => (y i).strict)
      (fun i => (y i).strict) x.strict (fun i => (y i).homogeneous) x.homogeneous x.fixed
      (k := 1) le_rfl (half_pos hc) (D := B*exp c*(1-exp (-(c/2)))⁻¹)
      (.of_forall fun i => ?_) (.of_forall fun i => ⟨(y i).fixed,rfl⟩) ih
    have ht := (slim_lower (hs i (n+1) z) (by omega) hk).decays (by decide) hc
    rw [pow_succ',mul_apply_eq_comp] at ht
    exact ht

theorem crude_limit [l.NeBot] (hp : Words l p q) (hk : 2 ≤ k) (hc : 0 < c)
    (hs : ∀ i, (g i).Crude k c C e)
    (ha : ∀ z, Follows l p q (fun i => (g i).seed z) (f.seed z)) :
    f.Crude k c C e := fun n z =>
  Lifting.slim_limit (fun i => (y i).strict) x.strict hp (by omega)
    (powers_follow hp hk hc hs ha z n) (fun i => hs i n z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate
end
