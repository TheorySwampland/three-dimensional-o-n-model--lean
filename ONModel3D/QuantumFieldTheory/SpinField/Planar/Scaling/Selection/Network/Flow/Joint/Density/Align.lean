module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Calibration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Solve

/-! Produce the common contact gauge from signed covariance without changing the measured law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open QFTInfra.Foundation (Point)
open Letter.Period Letter.Period.Magnetic.Germ
open Letter.Period.Magnetic.Print (Character)
open Mark (Book Similar Center Dilates moment)
open scoped Matrix Classical

variable {κ τ J : Type} [CommRing J] [Algebra ℝ J]
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {F : Frame κ} {N : Tuning κ} {o : F.Tables} {V : Family → ℝ} {r : ℕ} {u : Wide}
    {x : (Fin r → ℝ) → Table.Map F.Tone}
    {D : Fin r → MvPowerSeries (Fin r) ℝ} {M : ℕ}
    {π : Reading (Separated.Quotient D M) J} {T : Fin r → J}
    {s : F.Solvable τ N r o V} {b : Book κ}
    {L : Mark.Space J →ₗ[J] J} {d : Module.End J (κ → J)}
    {χ : ℝ → J} {I : Family → Point 2 → J} {m : J}

local notation "Y₀" => word D M π o u x
local notation "P₀" => matrixRead D M π u x
local notation "A₀" => result D M π T u x
local notation "D₀" => Matrix.of (Book.entry d)
local notation "q₀" => χ F.ratio.val
local notation "e₀" => χ ((F.period^N.soft)⁻¹)
local notation "W₀" => Wall.pointColumn F L (e₀)
local notation "H₀" => F.halo N s.motor.density s.motor.density_weight s.motor.zeroth s.motor.zeroth_weight
local notation "X₀" => endpoints D M π s.motor u x
local notation "U₀" => π ∘ read o u x D M (F.husks N s.motor.zeroth s.motor.zeroth_weight)
local notation "R₀" => fun t => sumOf (Annulus.near F N (moment L) I (e₀) m t)

namespace Actual

variable (a : Actual s u x D M π T b L d χ I)



open Letter.Period.Magnetic.Insertion.Physical (Boundary)
open ContinuousLinearMap (adjoint)
open Eliminate (realize)

variable {Q : FieldLaw 2} {Δ : ℝ} (p : Boundary Q Δ F N V b)
    (hz : ∀ j, MvPowerSeries.constantCoeff (D j) = 0)

open Color (turn)
open Recovery.Letter.Restart.Symmetry (Signed)

include a hz p in
omit [Nonempty κ] in
set_option maxHeartbeats 1500000 in
theorem aligned [Nontrivial J] (m : J) (hk : ∀ g : Signed (Fin 2), Mark.Keeps L g)
    (hi : Color.SignedAt I) :
    ∃ δ, Aligned F N L I (e₀) m δ := by
  obtain ⟨v,hv⟩ := p.right
  have hc := a.base_lift p hz
  have hw : Color.Covariant (turn p.spectrum p.basis) (W₀) := by
    have he : W₀ = fun c => Annulus.inputRow F N c
        (fun t => e₀ * moment L (Annulus.plain t)) := funext a.pointColumn
    rw [he]
    exact Color.covariant p.spectrum p.basis a.ends a.ample.margins hv
      (Color.moment_painted b hk _)
  have hn := hc.basis hw
  have hy : Color.Covariant (turn p.spectrum p.basis)
      (fun c => Annulus.inputRow F N c (sumOf ∘ Annulus.near F N (moment L) I (e₀) m)) :=
    Color.covariant p.spectrum p.basis a.ends a.ample.margins hv
      (Color.integrated_painted b hk hi F N _ _)
  have ht := Color.orthogonal p.spectrum p.basis
  exact Color.proportional (Color.scalar ht hn hw) (Color.scalar ht hn hy)
    (hc.pivot (separated p))

end Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
