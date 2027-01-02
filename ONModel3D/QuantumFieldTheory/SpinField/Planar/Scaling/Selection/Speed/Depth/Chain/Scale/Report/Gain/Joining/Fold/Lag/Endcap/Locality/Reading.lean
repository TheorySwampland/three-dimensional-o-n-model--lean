module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Locality.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Locality.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Locality.Bundle
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Both the actual clipped product and its original normalized reference pair start in the same annulus with the same comparison charges. -/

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
    {hb : Baseline U s (-(j:ℤ))} {ε H J Z : ℝ}
    {w : List Signal.Mark}
local notation "Y₀" => Survey.shell m g (thickness 4 j)
local notation "r₀" => Arm.test ε k j
local notation "Q₀" => table hb S₀ x

set_option maxHeartbeats 1800000 in
theorem both (u : Placed m N (C*j) (start m j) 0) (hN : 3 ≤ N)
    (a : Place m C j d 0) (b : Place m C j d (axis d))
    (ha : Forecast hc mark hb x k ε H (Z+H+1) a)
    (hb' : Forecast hc mark hb x k ε H (Z+H+1) b) (hJ : 1 ≤ J) (n : ℕ) :
    Packed K Q₀ (C*j) N k r₀ ↑V₀ (pair mark U s x a b)
      (exp (ceiling H J*j)) (exp (-Z*j)) (Density.Still.charge J (6*ε) j n) :=
  (combined u hN a b ha hb').mono (pair_bound hJ j H)
    (difference (by have := a.base; have := a.large; omega) H Z) (pair_output hJ ε j n)

set_option maxHeartbeats 1800000 in
theorem clipped (u : Placed m N (C*j) (start m j) 0) (h : Expense.Record K g j w)
    (hC : 1 ≤ C) (e : Survey.sites K Y₀ w ⊆ S₀)
    (hb : Baseline U s (-(j:ℤ))) (x : X) (mark : Fin 2 → A → ℝ)
    (hJ : 1 ≤ J) (hH : 3 ≤ H) (he : 0 < ε) (hu : ε ≤ 1) (k : ℕ) (Z : ℝ) :
    let T := Survey.panel K Y₀ mark w
    let G := Profile.test U s (-(j:ℤ)) (S := T.sites)
    Packed K (table hb S₀ x) (C*j) N k (Arm.test ε k j) ↑V₀
      (TreeJet.report (Density.Still.channel e) (Density.Still.clipped T G x T.legs J ε k j))
      (exp (ceiling H J*j)) (exp (-Z*j)) (Density.Still.charge J (6*ε) j w.length) := by
  have hv := charge_le hJ he.le hu hH h.parcel.count
  exact (word u h hC e hb x mark hJ ε k (exp_pos _).le (TreeJet.test_le he _ _)).mono
    hv.1 (exp_pos _).le hv.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Locality
end
