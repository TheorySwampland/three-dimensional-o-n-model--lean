module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Internal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Anchor
import Mathlib.Tactic.Positivity

/-! Freeze the scalar subtraction on singletons and keep every original
vector. Multi-cell coordinates have no scalar part. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit

open Finset Atlas Pressure.Geometry
open Spherical.Projection
open Spherical.Projection.Carrier
open scoped Classical
open Network.Flow
open Spherical.Projection.Registration (Model)
open Letter.Period.Magnetic (N)
open Mixed (Graph)
open Cost (Stage)

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A}
    {κ E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {F : Frame κ} {M : Model F}
    {c D B p δ R Z H L C : ℝ} {k : ℕ}

set_option maxHeartbeats 530000
set_option synthInstance.maxHeartbeats 120000

local notation "W₀" => Carrier.Common E
local notation "σ" => (1/((n*b:ℕ):ℝ))
local notation "ρ" => (1/(n:ℝ))
open Real (exp)

variable (a : Carrier.Common E →L[ℝ] ℝ)

def scalar (a : Carrier.Common E →L[ℝ] ℝ) (i : Finset (Cell n)) :=
  if i.card = 1 then a else 0

theorem scalar_one (i : Cell n) : scalar a {i} = a := ite_eq_left (card_singleton i)

theorem scalar_many (i : Finset (Cell n)) (h : ∀ x, i ≠ {x}) : scalar a i = 0 :=
  ite_eq_right fun he => (not_exists.mpr h) (card_eq_one.mp he)

theorem scalar_invariant (f : Carrier.Common E ≃ₗᵢ[ℝ] Carrier.Common E)
    (hf : ∀ z, a (f z) = a z) (i : Finset (Cell n)) (z : W₀) :
    scalar a i (f z) = scalar a i z := by
  unfold scalar
  split
  · exact hf z
  rfl

theorem scalar_mirror (hf : ∀ z, a (Reflected.change Reflected.action z) = a z)
    (i : Finset (Cell n)) (z : W₀) :
    scalar a (mirror i) (Reflected.change Reflected.action z) = scalar a i z := by
  rw [scalar,mirror_card]
  exact scalar_invariant a _ hf i z

def gauge (n : ℕ) (ha : 0 ≤ A)
    (hb : 0 < b) (hk : 0 < k) (hp : 0 ≤ p)
    (hc : 1 ≤ c) (e : Carrier.Common E) (he : ‖e‖ ≤ c) (hd : ‖a‖ ≤ D) :
    Cost.Gauge (canvas n ha) (Carrier.Common E) (Carrier.Common E) k b p c D 1 where
  base := by exact_mod_cast hb
  power := hp
  tick := hk
  factor := hc
  positive := (norm_nonneg _).trans hd
  budget := zero_le_one
  empty := e
  small := he
  read := scalar a
  take _ := 1
  scalar i _ := by
    refine le_trans ?_ (le_mul_of_one_le_right ((norm_nonneg _).trans hd)
      (Real.one_le_exp (by positivity)))
    unfold scalar
    split
    · exact hd
    rw [norm_zero]
    exact (norm_nonneg _).trans hd
  vector _ _ := ContinuousLinearMap.norm_id_le

variable (hb : 0 < b) (hk : 0 < k) (hp : 0 ≤ p)
    (hc : 1 ≤ c) (e : Carrier.Common E) (he : ‖e‖ ≤ c) (hd : ‖a‖ ≤ D)

theorem gauge_even (x : Record n ha (Carrier.Common E))
    (f : Carrier.Common E ≃ₗᵢ[ℝ] Carrier.Common E) (hx : x.sign = Sign.action n ha f)
    (hf : ∀ z, a (f z) = a z) :
    x.Even (gauge a (n := n) (ha := ha) hb hk hp hc e he hd) := by
  intro i _ v
  rw [hx,Sign.apply]
  exact scalar_invariant a f hf i _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit
end
