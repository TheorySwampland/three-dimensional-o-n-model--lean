module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Physical.Boundary
import Mathlib.Tactic.NormNum

/-! Use the actual normalized point measurement and its separation estimate at the common base. -/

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

include p in
omit [Nonempty κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem separated : ∃ i, N.normal 0 i ≠ 0 := by
  have hB : 1 < F.ratio.val :=
    lt_of_lt_of_le (by norm_num : (1:ℝ) < 16) (Room.sixteen p.valid.fit)
  obtain ⟨e,_,hc,he,_⟩ := p.spectrum.point_channel hB p.control (a := 1) one_pos
  by_contra! h
  have hv : (Pi.single 0 1 : Fin 2 → ℝ) = 0 := by
    apply hc.read_injective
    rw [map_zero,ContinuousLinearMap.comp_apply,he,one_smul]
    funext i
    rw [Pi.zero_apply]
    have hi := h i
    rw [p.normal] at hi
    exact hi
  have he' := congrFun hv 0
  rw [Pi.single_eq_same,Pi.zero_apply] at he'
  exact one_ne_zero he'

include a hz p in
omit [Nonempty κ] in
theorem base_lift : Color.Lift N.normal (W₀) π (Separated.residue hz)
    (atZero F N o u x D M) (F.pointFactor N Δ) := by
  refine ⟨a.projection,?_,(F.pointFactor_pos N Δ).ne',
    fun _ hh => Letter.Period.Magnetic.Print.unit_of_residue hz hh⟩
  intro c i
  rw [a.reduce hz,p.reference_eq,p.valid.point_read,p.normal,pow_zero,one_apply_eq_self,
    map_smul,Pi.smul_apply,smul_eq_mul]
  rfl

end Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
