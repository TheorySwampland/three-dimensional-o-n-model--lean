module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Seed.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Template.Price
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Pack the point product into a terminal observation outside the inserted arm. The depth parameter of the bundle is exactly the physical table depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Seed

open Critical Network Finset WordJet TreeJet
open Reference (Channel)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos mem_move_box)
open Density.Outward (Place)
open Lag.Endcap
open Lag.Endcap.Template (Leg Locations)
open Lag.Endcap.Locality (Packed)
open Relay.Layout (domain)
open Real (exp log)
open scoped Classical Topology

variable {κ A I X : Type} [Fintype A] [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m C k j s n d l q r : ℕ} {p : I → Site} {z c : Site}
    {K : Channel (width m) A} {mark : Fin 2 → A → ℝ}
    {U : ℤ → Reference.Expansion ℕ A X} {x : X} {H M ε : ℝ}

variable {hc : Meet.Mixing.Interior K} {hb : Baseline U s (-(j:ℤ))}
local notation "J₀" => C*(2*j)

theorem packed (a : Locations m C (2*j) d l p)
    (hh : 0 < ‖c‖) (hl : 16*(l:ℝ) ≤ ‖c‖) (hr : 4*(r:ℝ) ≤ ‖c‖)
    (hJ : 384*width m ≤ J₀) (hn : q ≤ J₀) (hq : Fintype.card I ≤ q)
    (hj : 1 ≤ j) (col : I → Fin 2) (hH : 0 ≤ H) (he : 0 < ε)
    (hf : ∀ i, Lag.Endcap.Template.Leg hc mark hb x k (Arm.test ε k j)
      (exp (H*j)) (exp (-Template.ask H q M*j)) (exp (3*ε*j)) (a.positioned i)) :
    Lag.Endcap.Locality.Packed K (table hb (domain m J₀) x) J₀ 1 k (Arm.test ε k j)
      (StatisticalMechanics.move c (box r) : Set Site)ᶜ
      (Template.word mark U s (-(j:ℤ)) x d p col (fun i => (a.positioned i).point))
      (exp (Template.price H q*j)) (exp (-M*j)) (exp (Template.price (3*ε) q*j)) := by
  apply Template.package hH he hj hq
  exact Template.gather (fun i => single (a.positioned i) hJ hc) a.apart
    (outside_arm a hh hl hr) (hq.trans hn) (Real.one_le_exp_iff.mpr
      (mul_nonneg hH (Nat.cast_nonneg _))) (Real.exp_pos _).le (Real.exp_pos _).le
    (fun i => hf i (col i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Seed
end
