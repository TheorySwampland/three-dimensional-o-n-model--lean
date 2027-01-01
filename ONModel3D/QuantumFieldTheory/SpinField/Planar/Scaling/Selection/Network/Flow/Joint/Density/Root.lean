module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Near

/-! Pass a marked root through the measured bordered inverse and retain its physical normalization. -/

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


set_option maxHeartbeats 1800000 in
theorem corrected_marked {O : Family} {w : Sphere} {c : Fin 2} {z : J}
    (hc : Room.ClearAt F O w)
    (h : Annulus.Local F N (moment L) (Y₀) I (q₀) (e₀) m (D₀) (W₀) (O,w,c) z) :
    Sums (fun n => Annulus.total (Annulus.close F N (O,w,c) n)
        (I (Annulus.plain (O,w,c))) - m * z)
      (A₀ s.motor.touch (O,w,c) + δ * z) := by
  have h₁ := a.gauged.first (s := s) a.analytic a.base a.paid
  have h₂ := a.gauged.zeroth (s := s) a.analytic a.base a.paid
  have hh := husk_sum D M π a.analytic a.base a.ample s.motor h₂ (O,w,c)
  have hv := halo D M π T s.density rfl a.analytic a.base a.sound a.vacuum a.ample
    a.fit a.placement s.motor.zeroth s.motor.zeroth_weight hc c
  rw [funext h₂] at hv
  have hm := Annulus.masked_sum (m := m) hv (a.character.unit F.ratio.property) hh
  have he := h.eq (A := X₀) (H := A₀ H₀) (U := U₀) (R := R₀)
    (a.samples g c) (edge_sum D M π a.analytic a.base a.ample a.fit s.motor h₁ (O,w,c)) hh hm δ
  have ht := touch D M π T a.analytic a.base s.motor a.ample.bounds.one
    (O,w,c) (a.right g hn c)
  rw [a.gauged.soft (s := s) a.paid,a.point_solution g hn c] at ht
  change _ = (A₀ H₀ (O,w,c) - (U₀) (O,w,c) * m +
    X₀ (O,w,c) ⬝ᵥ (P₀ s.twin *ᵥ (Annulus.inputRow F N c (R₀) - δ • W₀ c))) *
      χ (F.period^N.soft) at ht
  rw [a.dual] at ht
  dsimp only at he
  rw [ht,he,mul_right_comm (e₀),a.character.inv (pow_pos F.period_pos _),
    one_mul,sub_add_cancel]
  exact sumOf_spec h.2.2

end Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
