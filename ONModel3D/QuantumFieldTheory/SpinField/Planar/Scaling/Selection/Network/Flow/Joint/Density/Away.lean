module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Swing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Pole

/-! Subtract the vacuum on the full marked hull and recover the unmasked exterior sum. -/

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


open Annulus (outputRow outerSum socket)

local notation "Z₁" => Mark.moment L
local notation "f₀" => (Mark.moment L ∘ F.lowWord)
local notation "v₀" => outputRow F (f₀)
local notation "y₀" => outputRow F (outerSum F N I)
local notation "t₀" => outputRow F (A₀ (F.tail N s.density rfl))
local notation "P₁" => P₀ (F.propagator s.ladder rfl (F.flat o) rfl)
local notation "K₁" => Block.full D M π u x
  (Symbol.bordered (F.propagator s.ladder rfl (F.flat o) rfl)
    (F.hollowed o) rfl rfl s.steady (fun _ : Fin 1 => N.vacuum) s.empty)
local notation "B₁" => Block.right (F.hollowed o) D M π u x
local notation "N₁" => Block.lower J (fun _ : Fin 1 => N.vacuum)

local notation "C₀" => observed u x D M π o
local notation "z₀" => F.exterior N s.density rfl (F.flat o) rfl Frame.wrap
  Frame.measurable_wrap Prod.snd measurable_snd 0 F.hulled
local notation "z₁" => F.exterior N s.density rfl (F.flat o) rfl Frame.shellsOnly
  Frame.measurable_shellsOnly Prod.snd measurable_snd 0 Weight.one

variable [FiniteDimensional ℝ J] {w : Family} {g : Sphere}
    (data : RemoteData F N (word D M π o u x) I d)
include a
include data

set_option maxHeartbeats 1500000 in
theorem away_marked (e : Room.Enclosure F w g)
    (h : Annulus.Remote F N (Y₀) I (D₀) (w,g))
    (hc : ∀ μ : Module.Dual ℝ J, Summable (fun n => μ (Annulus.far F N I (w,g) n))) :
    Sums (Annulus.far F N I (w,g)) (A₀ s.motor.away (w,g)) := by
  have h₁ : Y₀ vacant = 1 := one
  have h₀ := Annulus.remote_total (A := C₀) h (sumOf_spec hc) (a.exterior_sum e)
    (a.observed_series (w,g)) data
  have he := Annulus.remote_total (A := C₀)
    (data.1 vacant g (Annulus.vacant_enclosure e.power) Annulus.vacant_plain).1
    (Annulus.empty_far a.zero F N g) (a.bare_sum e.power w) (a.observed_series (vacant,g)) data
  have hv := Block.remote_read a.empty_inverse a.fixed_vacuum (a.hollow h₁)
    (a.swing_zero e h₁) (a.tail_row data)
  rw [a.far_pair]
  change Sums _ (A₀ z₀ (w,g) - Y₀ w * A₀ z₁ (w,g) +
      ((t₀ ᵥ* D₀) ᵥ* Block.top (K₁)) ⬝ᵥ (C₀ (w,g) - Y₀ w • C₀ (vacant,g)))
  rw [← Matrix.dotProduct_mulVec,← hv,dotProduct_sub,dotProduct_smul,smul_eq_mul]
  have hx : A₀ z₀ (w,g) - Y₀ w * A₀ z₁ (w,g) +
      ((y₀ ᵥ* D₀) ⬝ᵥ C₀ (w,g) - Y₀ w * ((y₀ ᵥ* D₀) ⬝ᵥ C₀ (vacant,g))) =
      sumOf (Annulus.far F N I (w,g)) := by
    rw [h₀,sub_add_sub_comm,← mul_add,← he,mul_zero,sub_zero]
  rw [hx]
  exact sumOf_spec hc

theorem away (e : Room.Enclosure F w g) (hp : Plain w) :
    Sums (Annulus.far F N I (w,g)) (A₀ s.motor.away (w,g)) :=
  a.away_marked data e (data.1 w g e hp).1 (data.1 w g e hp).2

end Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
