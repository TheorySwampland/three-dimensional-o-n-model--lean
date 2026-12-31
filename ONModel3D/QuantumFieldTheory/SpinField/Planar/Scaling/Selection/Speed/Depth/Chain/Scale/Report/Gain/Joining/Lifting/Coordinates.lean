module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Plane
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Multiply the local polynomial estimates only once. Correcting
a radius r input uses radius r+N, where N is the common support
of a finite right inverse. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting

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


open Spectrum (Base Band Admitted Damping)
variable {x : Base β K p} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α P R H : ℝ} {z : F}

open Meet.Reading.Orbit.Moment (two_le)

namespace Frame

variable {f : Frame x F} {N : ℕ}

/-- Coordinates of local readings, consistent under enlargement of the
box. The bound is on cylinders only, not an operator norm on the
infinite-volume Hilbert space. -/
structure Coordinates (f : Frame x F) (a N : ℕ) (C : ℝ) where
  read : ℕ → Hilbert p →ₗ[ℝ] F
  same : ∀ {r n} {V : Hilbert p}, r ≤ n → FixedOn x.strict r V → read n V = read r V
  cost : ∀ r V, FixedOn x.strict r V → ‖read r V‖ ≤ C*(1+(r:ℝ))^a*‖V‖
  support : ∀ z, FixedOn x.strict N (f.seed z)
  admitted : ∀ z, Admitted x (f.seed z)
  right : ∀ z, read N (f.seed z) = z

namespace Coordinates

variable (w : f.Coordinates a N C)

def Kernel (k : ℕ) (d : ℝ) : Prop :=
  ∀ (r : ℕ) (V : Hilbert p), Admitted x V → FixedOn x.strict r V →
    w.read r V = 0 → ∀ D : ℝ, NormLE p (4*k) D V → ∀ t : ℕ,
      NormLE p k (C*(1+(r:ℝ))^a*exp (-(d*t))*D) ((x.step^t) V)

omit [Nonempty A] in
theorem consistent (h : FixedOn x.strict r V) :
    w.read (r+N) (V - f.seed (w.read r V)) = 0 := by
  rw [map_sub,w.same (Nat.le_add_right _ _) h,w.same (Nat.le_add_left _ _) (w.support _),
    w.right,sub_self]

omit [Nonempty A] in
theorem support_sub (h : FixedOn x.strict r V) :
    FixedOn x.strict (r+N) (V - f.seed (w.read r V)) := by
  intro i hi
  rw [map_sub,h i (by omega),w.support _ i (by omega)]

omit [Nonempty A] in
theorem norm (hc : 0 ≤ C) (h : FixedOn x.strict r V) (hk : 2 ≤ k)
    (hv : NormLE p k D V) :
    ‖w.read r V‖ ≤ C*(1+(r:ℝ))^a*D :=
  (w.cost r V h).trans (mul_le_mul_of_nonneg_left
    ((two_le hk hv.1).trans hv.2) (by positivity))

omit [Nonempty A] in
theorem corrected (hc : 0 ≤ C) (hs : ∀ z, NormLE p k (C*‖z‖) (f.seed z))
    (h : FixedOn x.strict r V) (hk : 2 ≤ k) (hv : NormLE p k D V) :
    NormLE p k ((1+C*C)*(1+(r:ℝ))^a*D) (V - f.seed (w.read r V)) := by
  have hd := lpNorm_nonneg.trans hv.2
  have hr : (1:ℝ) ≤ (1+(r:ℝ))^a :=
    one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg r))
  refine (hv.sub (hs _) (by omega)).mono ?_
  refine (add_le_add (le_mul_of_one_le_left hd hr)
    (mul_le_mul_of_nonneg_left (w.norm hc h hk hv) hc)).trans_eq ?_
  ring

end Coordinates

def polynomial (N a : ℕ) (C : ℝ) := C*(1+(N:ℝ))^a*(1+C*C)

theorem polynomial_pos (N a : ℕ) (hC : 0 < C) : 0 < polynomial N a C := by
  unfold polynomial
  positivity

theorem polynomial_bound (N r a t : ℕ) (d : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    C*(1+((r+N:ℕ):ℝ))^a*exp (-(d*t))*((1+C*C)*(1+(r:ℝ))^a*D) ≤
      polynomial N a C*(1+(r:ℝ))^(a+a)*exp (-(d*t))*D := by
  have hr : 1+((r+N:ℕ):ℝ) ≤ (1+(r:ℝ))*(1+(N:ℝ)) := by
    rw [Nat.cast_add]
    linarith only [mul_nonneg (Nat.cast_nonneg r : (0:ℝ) ≤ r) (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hr a) hC) (Real.exp_pos _).le) (by positivity)).trans_eq ?_
  rw [polynomial,pow_add,mul_pow]
  ring

variable {w : f.Coordinates a N C}

theorem Coordinates.Kernel.power (h : w.Kernel k d) (hk : 2 ≤ k) (hC : 0 ≤ C)
    (hs : ∀ z, NormLE p (4*k) (C*‖z‖) (f.seed z))
    (ha : Admitted x V) (hr : FixedOn x.strict r V) (hv : NormLE p (4*k) D V) (t : ℕ) :
    NormLE p k (polynomial N a C*(1+(r:ℝ))^(a+a)*exp (-(d*t))*D)
      ((x.step^t) (V - f.seed (w.read r V))) := by
  have ht := h (r+N) _ (ha.sub (w.admitted _)) (w.support_sub hr) (w.consistent hr)
    _ (w.corrected hC hs hr (by omega) hv) t
  exact ht.mono (polynomial_bound _ _ _ _ _ hC (lpNorm_nonneg.trans hv.2))

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting
end
