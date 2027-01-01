module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Channels

/-! Recover the measured contact solution up to its single normalization mode. -/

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
local notation "R₀" => (sumOf ∘ Annulus.near F N (moment L) I (e₀) m)

namespace Actual

variable (a : Actual s u x D M π T b L d χ I)

include a

variable [FiniteDimensional ℝ J]
    (g : ContactData F N L (word D M π o u x) I (χ F.ratio.val) (χ (F.finer N.soft).val) m d)
    {δ : J}

local notation "G₀" => F.propagator s.ladder rfl s.climb rfl
local notation "B₀" => F.fixed N s.motor.zeroth s.motor.zeroth_weight
local notation "K₀" => Block.full D M π u x
  (Symbol.bordered G₀ B₀ rfl rfl s.steady N.normal s.point)
local notation "S₀" => colors D M π T u x s.motor.near
local notation "V₀" => Block.lower J N.normal

def Aligned (F : Frame κ) (N : Tuning κ) (L : Mark.Space J →ₗ[J] J)
    (I : Family → Point 2 → J) (e m δ : J) : Prop :=
  ∀ c, Block.lower J N.normal *ᵥ Annulus.inputRow F N c
      (fun t => sumOf (Annulus.near F N (moment L) I e m t)) =
    δ • (Block.lower J N.normal *ᵥ Wall.pointColumn F L e c)

omit [FiniteDimensional ℝ J] in
theorem point_inverse :
    K₀ * Block.bordered (P₀ G₀) (Block.right B₀ D M π u x) (V₀) = 1 :=
  Block.read_inverse G₀ B₀ N.normal D M π a.analytic a.base rfl rfl s.steady s.point

omit [FiniteDimensional ℝ J] in
theorem point_source (c : Fin 2) :
    S₀ c = Block.solve (K₀) (Annulus.inputRow F N c (A₀ H₀)) := by
  let V := F.source N s.density rfl s.motor.zeroth s.motor.zeroth_weight
  have hv : colors D M π T u x V c = Annulus.inputRow F N c (A₀ H₀) :=
    funext fun i => source D M π T a.analytic a.base N s.density rfl
      s.motor.zeroth s.motor.zeroth_weight a.paid i c
  rw [← hv]
  exact respond D M π T a.analytic a.base
    (Symbol.bordered G₀ B₀ rfl rfl s.steady N.normal s.point) rfl V rfl c

omit [FiniteDimensional ℝ J] in
theorem point_border (c : Fin 2) (i : κ) :
    Block.right B₀ D M π u x i c = Annulus.inputRow F N c (U₀) i :=
  fixed D M π a.analytic a.base N s.motor.zeroth s.motor.zeroth_weight a.paid i c

include g in
set_option maxHeartbeats 900000 in
theorem point_solution (hn : Aligned F N L I (e₀) m δ) (c : Fin 2) :
    S₀ c = Sum.elim (Annulus.inputRow F N c (R₀) - δ • W₀ c) (Pi.single c m) := by
  rw [a.point_source]
  exact Annulus.solution (A := X₀) (H := A₀ H₀) (U := U₀) (R := R₀) (W := W₀)
    (a.samples g c) a.point_kernel (a.stress c) a.point_inverse
    (a.point_border c) (a.pointColumn c) (hn c)

end Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
