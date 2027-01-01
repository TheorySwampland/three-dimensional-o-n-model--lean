module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Start
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Sheet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Posterior
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Control one step of the omitted exterior hierarchy on the physical channel experiment. -/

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
open Chain.Scale.Report.Gain.Carrier.Balance (attach Moment)

variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} (hp : ∀ S x, 0 < entries p S x) (hq : ∀ S x, 0 < entries q S x)
    {H J : ℕ → Layers A} {E B D P : ℝ} {f g : Word A N → Direction}

local notation "π₀" => extract (le_combine N m)
local notation "π₁" => (extract (le_combine N m) ∘ Prod.fst (β := Word A N))
local notation "Ω" => Sheet.law hc hp N
local notation "W₀" => Marginal.weight H (combine N m)
local notation "V" => Marginal.weight J N
local notation "e₀" => (Exterior.read (box n) : Word A (combine N m) → _)
local notation "e₁" => (Exterior.read (box n) : Word A N → _)

def nextTest (H : ℕ → Layers A) (f : Word A N → Direction) :=
  reverseStep (table p hp (box (combine N m))) (kernel (Meet.Terminal.support hc N))
    (Marginal.weight H (combine N m)) (f ∘ extract (le_combine N m))

def crossPrice (E B D P : ℝ) := B*P*B + payment E B B B D + B*P*B

theorem cross (ht : K.push p = q) (hr : 0 < r) (hP : 0 ≤ P)
    (h : Sheet.Ready hc hp hq H J e₁ k r E B)
    (hf : BoundedJet (table p hp (box N)) k (2*(2*(2*(2*r)))) D f)
    (ho : BoundedJet Ω k (2*(2*r)) P (fun x =>
      conditional (Ω).mass (e₀ ∘ Prod.fst) (W₀ ∘ Prod.fst) (f ∘ π₁) x - g (π₀ x.1))) :
    BoundedJet Ω k r (crossPrice E B D P) (fun x =>
      conditional (table q hq (box N)).mass e₁ V (nextTest hc hp H f) x.2 -
        conditional (Ω).mass (e₁ ∘ Prod.snd) (W₀ ∘ Prod.fst) (g ∘ π₁) x) := by
  obtain ⟨L,hl,_,hR,hz,hy,hi⟩ := h
  have ha : ∀ u, (Ω).mean (u ∘ π₁) = (table p hp (box N)).mean u :=
    input_box hp (Meet.Terminal.support hc N) (Critical.Cut.box_subset (le_combine N m))
  refine transfer_sheet (W := W₀ ∘ Prod.fst) (U := V) (G := nextTest hc hp H f)
    (L := L ∘ Prod.snd) (f := f ∘ π₁) (A := g ∘ π₁)
    hr (output_box hp hq (Meet.Terminal.support hc N) ht)
    (fun _ _ h' => congrArg e₀ h') (outer_shield hc hp n N)
    (fun _ _ h' => congrArg W₀ h') (fun _ _ h' => congrArg (f ∘ π₀) h')
    (fun x => Marginal.weight_one H _ x.1) (Marginal.weight_one J N)
    (fun x y h' => hl x.2 y.2 h') hR
    ((bounded_pull ha (by omega : 0 < 2*(2*(2*(2*r)))) k f).mpr hf)
    hz hy hi ?_ ho
  have he : conditional (Ω).mass Prod.snd (W₀ ∘ Prod.fst) (f ∘ π₁) =
      nextTest hc hp H f ∘ Prod.snd :=
    reverse_lift (table p hp (box (combine N m))) (kernel (Meet.Terminal.support hc N))
      W₀ (f ∘ π₀)
  rw [he]
  apply Moment.uniform _ _ hP
  intro x
  simp only [Function.comp_apply,sub_self,map_zero,abs_zero]
  exact hP

end Advance


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
