module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Observed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.ExteriorSum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.ExteriorRow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Vacuum

/-! Identify the measured vacuum mode and annihilate the actual swing at the same hull radius. -/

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
theorem absorbed (e : Room.Enclosure F w g) :
    Y₀ w = (v₀ ᵥ* D₀) ⬝ᵥ C₀ (w,g) :=
  Annulus.absorb (A := C₀) (t := (w,g))
    (wrap_series D M π a.analytic a.base a.ample a.fit (w,g))
    (Wall.vacuum a.fit a.printed a.ends a.placement a.similar e)
    (a.observed_series (w,g))

omit [Nonempty κ] in
theorem fixed_vacuum :
    (v₀ ᵥ* D₀) ᵥ* P₁ = v₀ ᵥ* D₀ := by
  refine Annulus.same (A := C₀) a.vacuum_kernel (Wall.bridge a.fit a.printed a.placement)
    (fun k => a.observed_series (socket F k)) ?_
  intro k
  have hq : ∃ n : ℤ, Frame.unit.2.val = F.period^n := ⟨0,(zpow_zero _).symm⟩
  have he : Room.Enclosure F (F.lowWord k) (resize F.ratio Frame.unit) :=
    Room.core_enclosure a.fit a.placement hq k
  have hv := a.absorbed he
  rw [b.state_eq L d a.printed he.proper.legal he.proper.tuned,
    b.plain L d a.fit he.proper.legal (F.lowWord_plain k)] at hv
  exact hv

omit [Nonempty κ] in
theorem hollow (h₁ : Y₀ vacant = 1) :
    ((v₀ ᵥ* D₀) ᵥ* B₁) 0 = 1 := by
  have hq : ∃ n : ℤ, Frame.unit.2.val = F.period^n := ⟨0,(zpow_zero _).symm⟩
  have hv := a.absorbed (Annulus.vacant_enclosure hq)
  exact (Finset.sum_congr rfl fun i _ =>
    congrArg ((v₀ ᵥ* D₀) i * ·) (a.empty_column i 0)).trans (hv.symm.trans h₁)

omit [Nonempty κ] in
theorem swing_zero (e : Room.Enclosure F w g) (h₁ : Y₀ vacant = 1) :
    (v₀ ᵥ* D₀) ⬝ᵥ (C₀ (w,g) - Y₀ w • C₀ (vacant,g)) = 0 := by
  rw [dotProduct_sub,dotProduct_smul,← a.absorbed e,← a.absorbed
    (Annulus.vacant_enclosure e.power),h₁,smul_eq_mul,mul_one,sub_self]

end Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
