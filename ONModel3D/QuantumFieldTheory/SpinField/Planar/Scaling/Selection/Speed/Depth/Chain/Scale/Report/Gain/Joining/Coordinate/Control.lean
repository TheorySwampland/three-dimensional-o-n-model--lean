module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Input
import Mathlib.Tactic.Positivity

/-! Fix the reading before choosing an inverse for its restriction
to the panel. Its growth bound and its null space are independent
of that choice. -/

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

structure ReadBound (x : Base β L q) (M : ℕ → Hilbert q →ₗ[ℝ] F) (a : ℕ) (C : ℝ) : Prop where
  same : ∀ {n r V}, n ≤ r → FixedOn x.strict n V → M r V = M n V
  cost : ∀ r V, FixedOn x.strict r V → ‖M r V‖ ≤ C*(1+(r:ℝ))^a*‖V‖

variable {j : ℕ} {B T : ℝ}

theorem ReadBound.mono (h : ReadBound x M a C) (hj : a ≤ j) (hB : C ≤ B) (hb : 0 ≤ B) :
    ReadBound x M j B :=
  ⟨h.same,fun r V hv => (h.cost r V hv).trans
    (mul_le_mul_of_nonneg_right (Lifting.Frame.grow hB hb hj r) (norm_nonneg _))⟩

variable [FiniteDimensional ℝ F] (w : Panel β F N) (D : F ≃ₗ[ℝ] F)

def ReadBound.coordinates (h : ReadBound x M a C) (hr : w.Right x (M N) H) :
    (w.frame x (M N) D).Coordinates a N C where
  read := M
  same := h.same
  cost := h.cost
  support := w.frame_support x (M N) D
  admitted := w.frame_admitted x (M N) D
  right := hr.exact_read

variable [Nonempty A]

def Damps (x : Base β L q) (M : ℕ → Hilbert q →ₗ[ℝ] F)
    (k a : ℕ) (d C : ℝ) : Prop :=
  ∀ {f : Frame x F} {j N : ℕ} {B r : ℝ} (u : f.Coordinates j N B),
    u.read = M → r ≤ d → a ≤ j → C ≤ B → 0 ≤ B → u.Kernel k r

omit [FiniteDimensional ℝ F] in
theorem Damps.of_estimate (h : ∀ (r : ℕ) (V : Hilbert q), Admitted x V →
    FixedOn x.strict r V → M r V = 0 → ∀ D : ℝ, NormLE q (4*k) D V → ∀ t : ℕ,
      NormLE q k (C*(1+(r:ℝ))^a*exp (-(d*t))*D) ((x.step^t) V)) :
    Damps x M k a d C := by
  intro f j N B r u hu hr hj hC hb n V hv hn hz T ht t
  rw [hu] at hz
  have he := Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg t : (0:ℝ) ≤ t)))
  refine (h n V hv hn hz T ht t).mono (mul_le_mul_of_nonneg_right ?_ (lpNorm_nonneg.trans ht.2))
  exact mul_le_mul (Lifting.Frame.grow hC hb hj n) he (Real.exp_pos _).le (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate
end
