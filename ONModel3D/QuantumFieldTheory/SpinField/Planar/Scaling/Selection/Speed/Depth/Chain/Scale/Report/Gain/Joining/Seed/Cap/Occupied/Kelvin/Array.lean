module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Kelvin.Atom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Kelvin.Join

/-! Integrate the right point inputs first, then the left ones. This only needs separate testing and point identities, including coincident points across the two original charts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Kelvin

open MeasureTheory Critical Network Network.Flow
open Finset hiding fold
open QFTInfra.Foundation (Point Config)
open Stress.Multiple.Expansion.Window (Block)
open Precision.Visit (vacant vacant_integral)
open Letter.Period.Magnetic.Initial (Separate)
open Letter.Period.Magnetic.Initial.Window (block emit fold fold_mul recursive OnPoints)
open Network.Flow.Slot (Mass)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u q b : ℝ} {n k : ℕ}
    {θ : Wide} {Δ : ℝ} (c : Point 2) (r : Spacing)
    {g : Letter.Period.Magnetic.Initial.Layout F u q}
    {K : Interaction.Kernel 2}
    {M : Letter.Period.Magnetic.Placement.Layout F u b n}
    {H : Letter.Period.Magnetic.Placement.Layout F u b k}
local notation "Poly" => Letter.Period.Magnetic.Initial.Polynomial q
local notation "Sample" => Letter.Period.Magnetic.Initial.Sample
local notation "physical" => Mobius.Table.value K
local notation "shifted" => opposite c r Δ

variable {φ : (Fin n → Mass F u) → (Fin k → Mass F u) → ℝ}

theorem arrays (hw : Letter.Period.Magnetic.Initial.Admissible F θ Δ)
    (hf : ∀ y, Separate (fun x => φ x y)) (hh : ∀ x, Separate (φ x))
    (he : AtPoints c r g θ Δ K M H φ) (p : Fin n → Poly) (d : Fin k → Poly)
    (hd : ∀ i, Clear c (tested Δ H d i)) :
    φ (fun i => (p i).mass g hw) (fun j => (d j).mass g hw) =
      fold vacant (tested Δ M p) (fun t => fold vacant (inverted c r Δ ∘ tested Δ H d)
        (fun s => physical (t*s))) := by
  let U := inverted c r Δ ∘ tested Δ H d
  let G := fun t => fold vacant U (fun s => physical (t*s))
  have hg : ∀ (a : ℝ) t, G (a • t) = G t * a := by
    intro a t
    unfold G
    have hs : (fun s => physical ((a • t)*s)) = fun s => physical (t*s) * a := by
      funext s
      rw [smul_mul_assoc,map_smul,smul_eq_mul,mul_comm]
    rw [hs,fold_mul]
  refine recursive hw (hf _) (r := M.scale) (z := M.center) (b := vacant) ?_ hg p
  intro x hx
  rw [vacant_integral,mul_one]
  let v := ∏ i, emit g Δ (M.scale i) (M.center i) (x i)
  let W := fun t => physical (v*t)
  have hw' : ∀ (a : ℝ) t, W (a • t) = W t * a := by
    intro a t
    rw [show W (a • t) = physical (v*(a • t)) from rfl,mul_smul_comm,map_smul,smul_eq_mul,
      mul_comm]
  change _ = fold vacant (inverted c r Δ ∘ tested Δ H d) W
  rw [fold_opposite c r Δ hd hw']
  refine recursive hw (hh _) (r := H.scale) (z := H.center) (b := vacant) ?_ ?_ d
  · intro y hy
    rw [vacant_integral,mul_one]
    exact he x y hx hy
  intro a t
  rw [Function.comp_apply,map_smul,hw']
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Kelvin
end
