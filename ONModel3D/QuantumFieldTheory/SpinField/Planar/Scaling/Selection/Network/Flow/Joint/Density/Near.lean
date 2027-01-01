module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Solve

/-! Identify the contact reading with the whole projected shell sum in the common point gauge. -/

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
variable (hn : Aligned F N L I (χ (F.finer N.soft).val) m δ)

include g hn

theorem right (c j : Fin 2) :
    S₀ c (.inr j) = if j = c then m else 0 := by
  rw [a.point_solution g hn,Sum.elim_inr,Pi.single_apply]

set_option maxHeartbeats 1500000 in
theorem contact {O : Family} {w : Sphere} (hc : Room.ClearAt F O w) (hp : Plain O) (c : Fin 2) :
    (R₀) (O,w,c) = e₀ * (A₀ s.motor.touch (O,w,c) +
      δ * moment L (Annulus.plain (O,w,c))) := by
  have hv := touch D M π T a.analytic a.base s.motor a.ample.bounds.one
    (O,w,c) (a.right g hn c)
  rw [a.gauged.soft (s := s) a.paid,a.point_source c] at hv
  change _ = (A₀ H₀ (O,w,c) - (U₀) (O,w,c) * m +
    X₀ (O,w,c) ⬝ᵥ (P₀ s.twin *ᵥ (Block.solve (K₀)
      (Annulus.inputRow F N c (A₀ H₀)) ∘ Sum.inl))) * χ (F.period^N.soft) at hv
  rw [a.dual] at hv
  have hx := Annulus.corrected (A := X₀) (H := A₀ H₀) (U := U₀) (R := R₀) (W := W₀)
    (a.samples g c) a.point_kernel (a.stress c) a.point_inverse
    (a.point_border c) (a.pointColumn c) (hn c) (a.sample g hc hp c) rfl
  rw [hv,hx,mul_add,mul_left_comm (e₀) _ (χ (F.period^N.soft)),
    a.character.inv (pow_pos F.period_pos _),mul_one,mul_left_comm (e₀) δ]
  erw [sub_add_cancel]

set_option maxHeartbeats 1000000 in
theorem corrected {O : Family} {w : Sphere} (hc : Room.ClearAt F O w) (hp : Plain O) (c : Fin 2) :
    Sums (fun n => Annulus.total (Annulus.close F N (O,w,c) n)
        (I (Annulus.plain (O,w,c))) - m * moment L (Annulus.plain (O,w,c)))
      (A₀ s.motor.touch (O,w,c) + δ * moment L (Annulus.plain (O,w,c))) := by
  have hv : Sums (Annulus.near F N (moment L) I (e₀) m (O,w,c)) ((R₀) (O,w,c)) :=
    sumOf_spec (g O w hc hp c).2
  have hh := a.character.inv (pow_pos F.period_pos N.soft)
  rw [mul_comm] at hh
  have ht := hv.left (χ (F.period^N.soft))
  rw [a.contact g hn hc hp c,← mul_assoc,hh,one_mul] at ht
  refine ht.congr fun n => ?_
  rw [Annulus.near,← mul_assoc,hh,one_mul]

end Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
