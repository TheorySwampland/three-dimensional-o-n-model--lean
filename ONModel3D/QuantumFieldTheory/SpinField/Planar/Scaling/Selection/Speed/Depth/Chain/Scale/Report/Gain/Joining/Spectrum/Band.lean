module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Constant

/-! The stationary comparison uses a single law and a single
symmetry action for all orders of the moment estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spectrum

open Finset Filter MeasureTheory Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Tier (Slim Symmetric Respects lo)
open Real (exp)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m n r k j a i t : ℕ} {p : Letters A} {β : Group3 →* Equiv.Perm A}
    {K : Channel (width m) A} {V W X Y Z : Hilbert p} {d D c C b B e E : ℝ}

section

structure Base (β : Group3 →* Equiv.Perm A) (K : Channel (width m) A) (p : Letters A) : Prop where
  homogeneous : Homogeneous p
  strict : Trace.Strict p
  symmetric : Symmetric β p
  interior : Meet.Mixing.Interior K
  respects : Respects β K
  fixed : K.push p = p

def Base.step (x : Base β K p) := Carrier.advance x.homogeneous x.strict x.fixed

def Base.root (x : Base β K p) (V : Hilbert p) :=
  Carrier.gradient x.homogeneous (canon x.strict V) 0

def Base.mean (x : Base β K p) := (Hilbert.sample p x.strict).law

def Base.project (x : Base β K p) := x.symmetric.projection x.respects

structure Admitted (x : Base β K p) (V : Hilbert p) : Prop where
  centered : x.mean V = 0
  invariant : x.project V = V

variable {x : Base β K p}

omit [Nonempty A] in
theorem Admitted.sub (h : Admitted x V) (g : Admitted x W) : Admitted x (V-W) :=
  ⟨by rw [map_sub,h.centered,g.centered,sub_zero],by rw [map_sub,h.invariant,g.invariant]⟩

set_option maxRecDepth 4096 in
theorem Admitted.step (h : Admitted x V) : Admitted x (x.step V) := by
  refine ⟨?_,?_⟩
  · exact ((Joining.Projection.adjoint_advance x.homogeneous x.strict x.interior x.fixed V).mean
      x.strict x.strict).trans (Joining.Projection.block_zero x.homogeneous x.strict h.centered m)
  rw [Base.project,Base.step]
  exact (x.symmetric.project_advance x.respects x.symmetric x.homogeneous x.strict x.fixed V).trans
    (congrArg x.step h.invariant)

theorem Base.project_box (x : Base β K p) (n : ℕ) (V : Hilbert p) :
    lo x.strict n (x.project V) = x.project (lo x.strict n V) := by
  rw [Base.project,x.symmetric.project,x.symmetric.project,map_smul,map_sum]
  refine congrArg ((Fintype.card Group3:ℝ)⁻¹ • ·) (sum_congr rfl fun g _ => ?_)
  exact (x.symmetric.action x.respects).operator_box x.fixed _ n V

theorem Admitted.localize (h : Admitted x V) (n : ℕ) : Admitted x (lo x.strict n V) := by
  exact ⟨((Hilbert.sample p x.strict).localize_law _ V).trans h.centered,
    (x.project_box n V).symm.trans (congrArg (lo x.strict n) h.invariant)⟩

end

/-! The block operator has the cost of the number of children
on each moment space. Its powers never require a higher order. -/

section

variable {x : Base β K p}

theorem step_bound (x : Base β K p) (hk : 0 < k) (hv : NormLE p k D V) :
    NormLE p k ((box m).card*D) (x.step V) :=
  hv.propagate x.homogeneous x.strict x.fixed hk

theorem power_bound (x : Base β K p) (hk : 0 < k) (hv : NormLE p k D V) (t : ℕ) :
    NormLE p k (((box m).card:ℝ)^t*D) ((x.step^t) V) := by
  induction t with
  | zero => simpa using hv
  | succ t ih =>
    rw [pow_succ',pow_succ' x.step,mul_apply_eq_comp,mul_assoc]
    exact step_bound x hk ih

theorem Admitted.power (h : Admitted x V) (t : ℕ) : Admitted x ((x.step^t) V) := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    rw [pow_succ',mul_apply_eq_comp]
    exact ih.step

omit [Nonempty A] in
theorem cut_fixed (x : Base β K p) (n : ℕ) (V : Hilbert p) :
    FixedOn x.strict n (lo x.strict n V) :=
  fun _ h => (Hilbert.sample p x.strict).localize_large (Critical.Cut.box_subset h) V

theorem power_split (x : Base β K p) (n t : ℕ) (V : Hilbert p) :
    (x.step^t) V = (x.step^t) (lo x.strict n V) + (x.step^t) (V - lo x.strict n V) := by
  rw [map_sub,add_comm,sub_add_cancel]

end

/-! Only the same low subspace at two moment orders is needed.
The remainder bound is required on local inputs alone. No choice
of lifting or of a basis enters the summation argument. -/

section

variable {x : Base β K p}

/-- Approximation of a power on a centered invariant cylinder. -/
def Damping (x : Base β K p) (L : Submodule ℝ (Hilbert p)) (k a : ℕ) (c C : ℝ) : Prop :=
  ∀ (t r : ℕ) (V : Hilbert p), Admitted x V → FixedOn x.strict r V →
    ∀ D : ℝ, NormLE p (4*k) D V →
    ∃ W ∈ L, NormLE p k (C*(1+(r:ℝ))^a*exp (-(c*t))*D) ((x.step^t) V - W)

/-- A common low band. The second-order estimate identifies the
limit, while the higher one bounds its moment without changing it. -/
structure Band (x : Base β K p) (k a : ℕ) (c C : ℝ) where
  space : Submodule ℝ (Hilbert p)
  smooth : ∀ W ∈ space, Slim x.strict k c (C*‖W‖) W
  detected : ∀ W ∈ space, ‖W‖ ≤ C*‖x.root W‖
  second : Damping x space 2 a c C
  high : Damping x space k a c C

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spectrum
end
