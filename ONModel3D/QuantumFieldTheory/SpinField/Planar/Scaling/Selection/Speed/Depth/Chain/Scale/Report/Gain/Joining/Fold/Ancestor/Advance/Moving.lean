module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Nearby
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Exterior.Full
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Polynomial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Transfer the exterior loss of a cropped test to the joint channel law, including the initial centered step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

namespace Advance

open Reference
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine le_combine child child_mem index_iff extract)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Taylor (table kernel)
open Marginal
open Exterior (read)

variable {A : Type} [Fintype A] {m N n k r : ℕ}
    {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)

open Update (Layers)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} (hp : ∀ S x, 0 < entries p S x)
    {H : ℕ → Layers A} {E B D P : ℝ} {U : Finset Site} {f g : Word A N → Direction}

local notation "π₀" => extract (le_combine N m)
local notation "π₁" => (extract (le_combine N m) ∘ Prod.fst (β := Word A N))
local notation "Ω" => Sheet.law hc hp N
local notation "W₀" => Marginal.weight H (combine N m)
local notation "μ" => table p hp (box (combine N m))
local notation "ν" => table p hp (box N)
local notation "W₁" => Marginal.weight H N
local notation "e₀" => (Exterior.read U : Word A (combine N m) → _)
local notation "e₁" => (Exterior.read U : Word A N → _)

open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Posterior (crop)

theorem subbox_mean (hn : n ≤ N) (u : Word A n → ℝ) :
    (table p hp (box N)).mean (u ∘ extract hn) = (table p hp (box n)).mean u :=
  Word.Survey.push_project p (Critical.Cut.box_subset hn) u

theorem crop_bound (hr : 0 < r) (hn : n ≤ N) {u : Word A n → Direction}
    (hu : BoundedJet (table p hp (box n)) k r D u) :
    BoundedJet (table p hp (box N)) k r D (crop hn u) :=
  (bounded_pull (subbox_mean hp hn) hr k _).mpr hu

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem crop_local (hn : n ≤ N) (h : n ≤ N/2) (k : ℕ) (u : Word A n → Direction) :
    Exterior.Local k (crop hn u) := by
  intro i _ x y e
  have he : extract hn x = extract hn y := by
    funext j
    exact e ⟨j.val,Critical.Cut.box_subset hn j.property⟩ (Critical.Cut.box_subset h j.property)
  exact congrArg (fun z => coeff i (u z)) he

theorem gap_near (hr : 0 < r)
    (hW : BoundedJet μ k (2*(2*r)) B W₀)
    (hI : BoundedJet μ k (2*r) B (fun x => (project univ (μ).mass e₀ W₀ x)⁻¹))
    (hV : BoundedJet ν k (2*(2*r)) B W₁)
    (hJ : BoundedJet ν k (2*r) B (fun x => (project univ (ν).mass e₁ W₁ x)⁻¹))
    (hf : BoundedJet ν k (2*(2*r)) D (f-g))
    (hg : BoundedJet μ k r E (fun x =>
      conditional (μ).mass e₀ W₀ (g ∘ π₀) x - conditional (ν).mass e₁ W₁ g (π₀ x))) :
    BoundedJet Ω k r (E + (B*D*B + B*D*B)) (fun x =>
      conditional (Ω).mass (e₀ ∘ Prod.fst) (W₀ ∘ Prod.fst) (f ∘ π₁) x -
        conditional (ν).mass e₁ W₁ f (π₀ x.1)) := by
  have hu := gap_change (subbox_mean hp (le_combine N m)) hr hW hI hV hJ hf hg
  exact outer_lift (input_pull μ (kernel (Meet.Terminal.support hc N))) hr
    (u := f ∘ π₀) (v := conditional (ν).mass e₁ W₁ f ∘ π₀) hu

theorem gap_zero (hr : 0 < r) (hn : n ≤ N) {u : Word A n → Direction}
    (hg : BoundedJet μ k r E (fun x =>
      conditional (μ).mass e₀ W₀ (u ∘ extract (hn.trans (le_combine N m))) x -
        conditional (table p hp (box n)).mass (Exterior.read U) (Marginal.weight H n) u
          (extract (hn.trans (le_combine N m)) x))) :
    let f₀ := crop hn (centeredTest (table p hp (box n)) (Exterior.read U)
      (Marginal.weight H n) u)
    BoundedJet Ω k r E (fun x =>
      conditional (Ω).mass (e₀ ∘ Prod.fst) (W₀ ∘ Prod.fst) (f₀ ∘ π₁) x - 0) := by
  intro f₀
  have he : (fun x => conditional (μ).mass e₀ W₀ (f₀ ∘ π₀) x - 0) =
      fun x => conditional (μ).mass e₀ W₀ (u ∘ extract (hn.trans (le_combine N m))) x -
        conditional (table p hp (box n)).mass (Exterior.read U) (Marginal.weight H n) u
          (extract (hn.trans (le_combine N m)) x) := by
    funext x
    rw [sub_zero]
    exact start_gap (p := μ) (a := extract (hn.trans (le_combine N m)))
      (Marginal.weight_one H _) (fun _ _ h => outer_read _ U h) x
  rw [← he] at hg
  exact outer_lift (input_pull μ (kernel (Meet.Terminal.support hc N))) hr
    (u := f₀ ∘ π₀) (v := fun _ => 0) hg


end Advance


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
