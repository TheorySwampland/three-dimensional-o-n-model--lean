module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Forward.Cylinder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Center.Statement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Read both centered tests on one row family and use the local row price on the conditional gap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Forward

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical
open UniqueCFT.Report (Law)
open Chain.Scale.Report.Gain.Carrier.Balance (attach)
open Reference
open Meet.Taylor (kernel table)
open Recovery.Layer.Band.Tree (combine le_combine extract)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
open Critical.Cut (box_subset)
open Update.Power (Pair)

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m s n M k r : ℕ} {K : Channel (width m) A} {p q : Letters A}
    (hc : Meet.Mixing.Interior K) (hp : ∀ S x, 0 < entries p S x)
    (hq : ∀ S x, 0 < entries q S x) {f : Reverse.Test A n}
    {y : ℕ → Pair A s} {J : ℕ → Update.Layers A} {E B D : ℝ}

variable {a t : ℕ} {P U δ : ℝ}
    {F : ℕ → Reverse.Row A s} {g : Word A (M/2) → Direction}
local notation "ρ" => table q hq (box M)
local notation "π₀" => extract (Nat.div_le_self M 2)
local notation "V" => Marginal.weight J M
local notation "read₀" => weighted (Update.average hq s) F

def bill (k M a : ℕ) (P δ U E B D : ℝ) :=
  1*δ + ((k:ℝ)+1)*(P*(1+M)^a*fee E B D) + U*δ

omit [Nonempty A] in
theorem subtract (hM : M ≤ s) (u v : Word A M → Direction) :
    read₀ (Posterior.crop hM (fun x => u x - v x)) =
      read₀ (Posterior.crop hM u) - read₀ (Posterior.crop hM v) := by
  simp only [weighted,Posterior.crop,Function.comp_apply,mul_sub,sum_sub_distrib]

set_option maxHeartbeats 900000 in
theorem ticket (ht : K.push p = q) (hr : 0 < r) (hP : 1 ≤ P)
    (hF : ∀ j < k, Reverse.Cost q r a P (F j))
    (h : Marginal.Sheet.Ready hc hp hq (fun j => (y j).1) J (Shift.outer M) k r E B)
    (hM : M ≤ s)
    (hT : Coordinate.Center.Ticket q hq M (fun u => read₀ (Posterior.crop hM u)) J k t δ)
    (hn : combine n m ≤ M) (hi : n ≤ M/4) (hf : ∀ u, |f u| ≤ 1)
    (hU : 1 ≤ U) (hu : BoundedJet (table q hq (box (M/2))) k t U g)
    (hg : BoundedJet ρ k (2*(2*r)) D
      (Posterior.projection hc hp y hn (pushed hc f) - g ∘ π₀)) :
    |coeff k (read₀ (Posterior.crop hM (g ∘ π₀))) -
      coeff k (read₀ (Posterior.crop (((le_combine n m).trans hn).trans hM)
        (fun x => C (f x))))| ≤ bill k M a P δ U E B D := by
  let f₀ := f ∘ extract (by omega : n ≤ M/2)
  have h₁ := hT 1 le_rfl _ (unit_bound _ k t (u := f₀) fun _ => hf _)
  have h₂ := hT U hU g hu
  dsimp only at h₁ h₂
  unfold centeredTest at h₁ h₂
  rw [subtract,map_sub] at h₁ h₂
  have he := weighted_change hq hr hP hF hM
    (g := conditional (ρ).mass (Shift.outer M) V ((fun x => C (f₀ x)) ∘ π₀))
    (u := conditional (ρ).mass (Shift.outer M) V (g ∘ π₀))
    (cylinder hc hp hq ht hr h hn hi hf hg)
  rw [abs_sub_comm] at h₂ ⊢
  exact (abs_sub_le _ _ _).trans (add_le_add
    ((abs_sub_le _ _ _).trans (add_le_add h₁ he)) h₂)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Forward
end
