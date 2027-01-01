module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Defect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin.Regular
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Recover the matrix of the prediction on the chosen seed
columns by increasing the support of the output reading. -/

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

open Carrier.Contact (Words Follows)
open Speed.Depth.Radial.Magnetic.Actual.Pin (op_limit)

namespace Frame

variable {f : Frame x F} {N : ℕ} {u : f.Coordinates a N C} {M : F →L[ℝ] F}

omit [NormedSpace ℝ F] in
theorem geometric_limit {u : ℕ → F} (hc : 0 < c)
    (hu : ∀ i : ℕ, ‖u (i+1)-u i‖ ≤ D*exp (-(c*i))) :
    CauchySeq u ∧ ∀ z, Tendsto u atTop (𝓝 z) → ∀ i : ℕ,
      dist (u i) z ≤ D*exp (-c)^i/(1-exp (-c)) := by
  have hh : exp (-c) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc)
  have h (i : ℕ) : dist (u i) (u (i+1)) ≤ D*exp (-c)^i := by
    rw [dist_comm,dist_eq_norm,← Real.exp_natCast_mul,mul_neg,mul_comm (i:ℝ)]
    exact hu i
  exact ⟨cauchySeq_of_le_geometric _ _ hh h,
    fun _ ht => dist_le_of_le_geometric_of_tendsto _ _ hh h ht⟩

def sample (u : f.Coordinates a N C) (z : F) (r : ℕ) : F :=
  u.observe (x.step (f.seed z)) r

def Reads (u : f.Coordinates a N C) (M : F →L[ℝ] F) : Prop :=
  ∀ z, Tendsto (sample u z) atTop (𝓝 (M z))

theorem sample_step (u : f.Coordinates a N C) (hC : 0 ≤ C) (hE : Envelope a c H)
    (hk : 2 ≤ k) (hv : f.Crude k c B e) (z : F) (i : ℕ) :
    ‖sample u z (i+1)-sample u z i‖ ≤ C*H*(B*exp e*‖z‖)*exp (-(c/2*i)) := by
  have ht := hv 1 z
  rw [pow_one,Nat.cast_one,mul_one] at ht
  exact u.step hC hE hk ht i

theorem sample_limit [FiniteDimensional ℝ F] (u : f.Coordinates a N C)
    (hC : 0 ≤ C) (hc : 0 < c) (hk : 2 ≤ k) (hv : f.Crude k c B e) (z : F) :
    ∃ b, Tendsto (sample u z) atTop (𝓝 b) := by
  let := FiniteDimensional.completeSpace ℝ F
  obtain ⟨H,_,hH⟩ := envelope a hc
  exact cauchySeq_tendsto_of_complete
    (geometric_limit (half_pos hc) (sample_step u hC hH hk hv z)).1

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting
end
