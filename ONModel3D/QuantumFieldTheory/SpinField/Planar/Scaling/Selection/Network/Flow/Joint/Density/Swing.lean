module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Outgoing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Distant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Reply

/-! Evaluate the actual exterior reply and its vacuum subtraction without changing tables. -/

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

omit a [Nonempty κ] [FiniteDimensional ℝ J] [Fintype κ] [DiscreteMeasurableSpace κ]
  [MeasurableSpace κ] in
theorem one : Y₀ vacant = 1 := by
  have he : Mark.datum o u x vacant = fun _ => 1 := by
    funext z
    rw [Mark.datum,Flow.value,ite_eq_left (show vacant.1 = 0 from rfl)]
  rw [word,he,sample_const,one_smul,map_one]

omit [Nonempty κ] [FiniteDimensional ℝ J] in
theorem zero : I vacant = 0 := by
  funext y
  have hh := a.vacuum (Annulus.vacant_proper F) rfl (y,Frame.unit.2)
    ⟨0,(zpow_zero _).symm⟩
  change (1:ℝ)^3 • I vacant y = 0 at hh
  simpa only [one_pow,one_smul,Pi.zero_apply] using hh

omit [FiniteDimensional ℝ J] in
theorem empty_inverse :
    K₁ * Block.bordered (P₁) (B₁) (N₁) = 1 :=
  Block.read_inverse (F.propagator s.ladder rfl (F.flat o) rfl)
    (F.hollowed o) (fun _ : Fin 1 => N.vacuum) D M π a.analytic a.base
    rfl rfl s.steady s.empty

omit [FiniteDimensional ℝ J] in
set_option maxHeartbeats 1700000 in
theorem far_pair (t : Hulled) :
    A₀ s.motor.away t = A₀ z₀ t - Y₀ t.1 * A₀ z₁ t +
      ((t₀ ᵥ* D₀) ᵥ* Block.top (K₁)) ⬝ᵥ (C₀ t - Y₀ t.1 • C₀ (vacant,t.2)) := by
  have ht := distant D M π T a.analytic a.base a.ample
    s.density rfl s.motor.far s.motor.far_weight t
  refine ht.trans (congrArg₂ (· + ·) rfl ?_)
  let K := Symbol.bordered (F.propagator s.ladder rfl (F.flat o) rfl)
    (F.hollowed o) rfl rfl s.steady (fun _ : Fin 1 => N.vacuum) s.empty
  have he (k) : A₀ s.motor.far k =
      ∑ i, F.ends.left i k • ((t₀ ᵥ* D₀) ᵥ* Block.top (K₁)) i := by
    have hr := reply D M π T a.analytic a.base s.twin rfl K rfl (F.tail N s.density rfl) rfl k
    rw [a.dual] at hr
    exact hr
  simp only [he]
  rw [reply_pair,a.observed_swing]

end Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
