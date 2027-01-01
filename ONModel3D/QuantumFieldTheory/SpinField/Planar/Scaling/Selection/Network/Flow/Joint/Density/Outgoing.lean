module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Mode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Exterior

/-! Pair the three exterior integrals with their measured series and recover the full outgoing row. -/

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

omit [Nonempty κ] in
theorem exterior_sum (e : Room.Enclosure F w g) :
    Sums (Annulus.wrapped F N I (w,g)) (A₀ z₀ (w,g)) := by
  have h := wrapped D M π T s.density rfl a.analytic a.base a.sound a.vacuum
    a.ample a.fit a.placement e
  exact (h.sums (fun _ => isUnit_one)).congr fun _ => one_mul _

omit [Nonempty κ] in
theorem bare_sum (q : ∃ n : ℤ, g.2.val = F.period^n) (w : Family) :
    Sums (Annulus.wrapped F N I (vacant,g)) (A₀ z₁ (w,g)) := by
  have h := bare D M π T s.density rfl a.analytic a.base a.sound a.vacuum
    a.ample a.fit a.placement q w
  refine (h.sums (fun _ => isUnit_one)).congr fun n => ?_
  rw [one_mul,Annulus.wrapped,Frame.wrap]
  dsimp only
  rw [Annulus.vacant_join]
  rfl

omit [Nonempty κ] in
theorem core_sum (k : Fin F.ends.count) :
    Sums (fun n => Annulus.total (Annulus.outer F N n) (I (F.core' k (Frame.unit,n))))
      (A₀ (F.tail N s.density rfl) k) := by
  have hq : ∃ n : ℤ, Frame.unit.2.val = F.period^n := ⟨0,(zpow_zero _).symm⟩
  have h := core D M π T s.density rfl a.analytic a.base a.sound a.vacuum
    a.ample a.fit a.placement hq k
  erw [tail D M π T a.analytic a.base a.ample s.density rfl k]
  exact (h.sums (fun _ => isUnit_one)).congr fun _ => one_mul _

omit [Nonempty κ] in
include data in
theorem tail_row : y₀ ᵥ* D₀ = t₀ ᵥ* D₀ + (y₀ ᵥ* D₀) ᵥ* P₁ := by
  have ha := fun k => a.observed_series (socket F k)
  exact Annulus.difference (A := C₀) a.vacuum_kernel
    (Wall.bridge a.fit a.printed a.placement) ha
    (Annulus.tail_total (A := C₀) data a.core_sum ha)

end Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
