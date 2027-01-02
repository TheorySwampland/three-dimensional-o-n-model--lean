module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Locality.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Locality.Packed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Outward.Forecast
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Join the two forecasts of the same unshifted reference, with its true color and its own inverse square root. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Locality

open Critical Filter Finset Real TreeJet
open Reference (Channel)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Relay.Layout (Placed domain size)
open Survey (extentBox thickness)
open scoped Classical Topology

variable {m C N j g n₀ : ℕ}

open Density.Outward (Place Forecast)
open Survey (axis)
open WordJet
variable {A : Type} [Fintype A] {K : Channel (width m) A}
    {hc : Meet.Mixing.Interior K} {p : Site} {d k s : ℕ}
local notation "S₀" => domain m (C*j)
local notation "V₀" => TreeJet.Layout.inner m ((C*j)^N) (start m j) 0
local notation "D₀" => TreeJet.Layout.outer m (2*C*j) (d/16)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {x : X} {mark : Fin 2 → A → ℝ}
    {hb : Baseline U s (-(j:ℤ))} {ε H Z : ℝ}

def pair (mark : Fin 2 → A → ℝ) (U : ℤ → Reference.Expansion ℕ A X)
    (s : ℕ) (x : X) (a : Place m C j d 0) (b : Place m C j d (axis d)) :=
  let v := Relay.Positive.divisor mark U s (-(j:ℤ)) x d
  (fun z : ↥S₀ → A => Exchange.Lift.read mark v 0 (z ⟨0,a.point⟩)) *
  (fun z : ↥S₀ → A => Exchange.Lift.read mark v 0 (z ⟨axis d,b.point⟩))

set_option maxHeartbeats 1800000 in
theorem combined (u : Placed m N (C*j) (start m j) 0) (hN : 3 ≤ N)
    (a : Place m C j d 0) (b : Place m C j d (axis d))
    (ha : Forecast hc mark hb x k ε H Z a)
    (hb' : Forecast hc mark hb x k ε H Z b) :
    Packed K (table hb S₀ x) (C*j) N k (Arm.test ε k j) ↑V₀ (pair mark U s x a b)
      (exp (H*j)*exp (H*j)) (exp (-Z*j)*exp (H*j)+exp (H*j)*exp (-Z*j))
      (exp (3*ε*j)*exp (3*ε*j)) := by
  obtain ⟨f,hf,h₀⟩ := ha 0
  obtain ⟨g,hg,h₁⟩ := hb' 0
  have hj : 2 ≤ C*j := by have := a.large_ratio; have := a.base; have := a.large; omega
  have hU := inside u a (by rw [norm_zero]; positivity)
  have hV := inside u b (Magnet.norm_axis d).le
  exact jointly hj (record a hc hN).bundle (record b hc hN).bundle (apart a)
    (Set.union_subset (coe_subset.mpr hU) (coe_subset.mpr hV)) hf hg (exp_pos _).le h₀ h₁

theorem pair_le (a : Place m C j d 0) (b : Place m C j d (axis d))
    (hε : 0 < ε) (hu : ε ≤ 1)
    (ha : Forecast hc mark hb x k ε H Z a)
    (hb' : Forecast hc mark hb x k ε H Z b) (z : ↥S₀ → A) :
    testNorm k 1 (pair mark U s x a b z) ≤ exp ((2*H+1)*j) := by
  obtain ⟨f,hf,_⟩ := ha 0
  obtain ⟨g,hg,_⟩ := hb' 0
  have ht := (hf.link.left.mul hg.link.left).bound z
  refine (Expense.restore hε k j _).trans ((mul_le_mul_of_nonneg_left ht
    (exp_pos _).le).trans ?_)
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) j)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Locality
end
