module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Input
import Mathlib.Tactic.Positivity

/-! A preliminary frame only specifies the seed. Give it the
one-step matrix obtained from its actual increasing-box readings. -/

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

variable {ι : Type} {l : Filter ι} {q : ι → Letters A} {y : ∀ i, Base β K (q i)}
    {g : ∀ i, Frame (y i) F} {v : ∀ i, (g i).Coordinates a N C} {R₁ : ι → F →L[ℝ] F}

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {L : F ≃ₗ[ℝ] G}
    {κ : ℝ} [FiniteDimensional ℝ F]

theorem measured [l.NeBot] (hp : Words l q p) (hC : 0 ≤ C) (hc : 0 < c)
    (hk : 2 ≤ k) (w : f.Input k a N c C d e)
    (w' : ∀ i, (g i).Input k a N c C d e) (ht : w.coordinate.Updates)
    (hl : LocalLimit l w.coordinate (fun i => (w' i).coordinate))
    (ha : ∀ z, Follows l q p (fun i => (g i).seed z) (f.seed z)) :
    ∃ T : ι → F →L[ℝ] F, Tendsto T l (𝓝 (Change.linear f.shift)) ∧
      ∀ i, Reads (w' i).coordinate (T i) := by
  have hk' : 2 ≤ 4*k := by omega
  choose T hT using fun i => operator (w' i).coordinate hC hc hk' (w' i).crude
  exact ⟨T,continuous_operator hp hC hc hk' (fun i => (w' i).crude)
    (M := Change.linear f.shift) ht hT hl ha,hT⟩

omit [FiniteDimensional ℝ F] in
theorem Reads.refit (ht : Reads u M) (hi : IsUnit M) :
    (u.refit (Change.action M)).Updates := by
  intro z
  change Tendsto (sample u z) atTop (𝓝 (Change.action M z))
  rw [Change.action_eq hi]
  exact ht z

omit [Nonempty A] [FiniteDimensional ℝ F] in
theorem input_rate (hd : 0 < d) (h : Change.Rate L f.shift 0) :
    Change.Rate L f.shift (d/2/2) := by
  intro z
  exact (h z).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by positivity)) (norm_nonneg _))

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting
end
