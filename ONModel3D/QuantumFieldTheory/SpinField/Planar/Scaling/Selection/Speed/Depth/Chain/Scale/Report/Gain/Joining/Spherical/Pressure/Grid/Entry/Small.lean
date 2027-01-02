module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Entry.Smooth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Entry.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Local.Margin
import Mathlib.Tactic.Linarith

/-! The same component estimate at three radii pays for the derivatives,
the initial error and the weighted derivative at the neutral point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Entry

open Finset Network.Flow
open Atlas (Cell)
open Spherical.Projection
open Registration (Model)
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open Grid.Orbit (mirror mirror_twice)
open Pressure.Convolution (Carried lift reversal reversal_lift)
open Reflected (reflect)
open Polarity (neg)
open scoped Classical

variable {κ : Type} {F F' : Frame κ} {M : Model F} {u s r δ B : ℝ}
    {n : ℕ} {A : ℝ}
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {i : Finset (Cell n)}
    (T : U →L[ℝ] U) (f : Finset (Cell n) → (Cell n → U) → N Graph)

set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 150000

local notation "turn" => Orientation.low n U
local notation "σ" => Projection.bundle (fun _ : Cell n => T)
local notation "X" => (Cell n → U)
local notation "θ" => (1/(n:ℝ))

open Pressure.Geometry (active)
open Grid.Orbit (mirror_live mirror_card spatial spatial_at)
open Slot (Mass)
open Grid.Actual (enter enter_read enter_mem enter_turn enter_spin)
open Chamber (each each_at)
open Coupling (spin compatible Natural)

variable (S : U →L[ℝ] Mass F' u) (P : Finset (Cell n) → N Graph →L[ℝ] U)
    (ha : 0 ≤ A) (b : ℕ) (p : ℝ) (k : ℕ)
local notation "W" => Spherical.Projection.Carrier.Common (Mass F' u)
local notation "fee₀" => Price.weight b p (4*k)

local notation "V₀" => store T f S P ha b p k

open Grid.Local (Depends Separate Pieces)

open Grid.Local (Budget Paid Triple)

variable {K D R C ξ₀ e : ℝ}

structure Small (ha : 0 ≤ A) (f : Finset (Cell n) → (Cell n → U) → N Graph)
    (K δ R : ℝ) : Prop where
  separate : ∀ j ∈ active n A ha, Separate (f j)
  depends : ∀ j ∈ active n A ha, Depends j (f j)
  smooth : ∀ j ∈ active n A ha, ContDiff ℝ 3 (f j)
  price : ∀ r, δ ≤ r → r ≤ 5*R → ∀ j ∈ active n A ha,
    ∀ x, ‖x‖ ≤ r → ‖f j x‖ ≤ (K*r)^max 2 j.card

structure Margin (ha : 0 ≤ A) (ξ₀ K R C δ s e : ℝ) : Prop where
  budget : Budget ha ξ₀ K R C
  small : 0 < δ
  first : δ ≤ s
  room : s ≤ R
  origin : (Local.price ξ₀ K*(δ+δ))^2 ≤ e
  error : C*δ ≤ e/2

open Filter
open scoped Topology

theorem margin (h : Budget ha ξ₀ K R C) (hs : 0 < s) (hu : s ≤ R) (he : 0 < e) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, Margin ha ξ₀ K R C δ s e := by
  filter_upwards [h.choose hs he] with δ hd
  exact ⟨h,hd.1,hd.2.2.1,hu,hd.2.2.2.1,hd.2.2.2.2⟩

variable {f ha}

namespace Small

variable (a : Small ha f K δ R)

def differential : Triple (V₀) :=
  Triple.of_smooth (store_smooth T f S P ha b p k a.smooth)

include a in
theorem pieces : Pieces (V₀) :=
  store_pieces T f S P ha b p k a.separate a.depends

variable (h : ∀ y, ‖T y‖ = ‖y‖)
    (hb : 1 ≤ b) (hp : 0 ≤ p) (hD : 1 ≤ D)
    (hP : ∀ j, 1 + ‖S‖*‖P j‖ ≤ D) (hK : 0 ≤ K)
    (m : Margin ha ξ₀ (charge b p k D*K) R C δ s e)

include a h hb hp hD hP hK m

theorem paid (hr : δ ≤ r) (hu : r ≤ 5*R) :
    Paid (V₀) (charge b p k D*K) r := fun _ hi _ hx =>
  payment T f S P ha b p k h hb hp hD hP hK (m.small.le.trans hr) (a.price r hr hu) hi hx

end Small

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Entry
end
