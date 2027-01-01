module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Control
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Use one weight comparison at the largest required order of moments throughout a step. -/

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

local notation "s₀" => order k r 0

omit [Nonempty A] in
theorem controls (hr : 0 < r) (hB : 0 < B)
    (h : Sheet.Ready hc hp hq H J e₁ k s₀ E B) :
    Controlled Ω (e₁ ∘ Prod.snd) (W₀ ∘ Prod.fst) k r (4*B+1) := by
  obtain ⟨_,_,_,hR,_,_,_⟩ := h
  have hs := order_pos k 0 hr
  have hw := Moment.lower hR.weight hB hs (by omega)
  have hi := Moment.lower hR.distant hB (by omega : 0 < 2*s₀) (by omega)
  rw [show 4*B+1 = 2*(2*B)+1 by ring]
  exact controlled hr (by positivity : 0 < 2*B) (fun x => Marginal.weight_one H _ x.1) hw hi

theorem exterior_step (ht : K.push p = q) (hr : 0 < r)
    (hB : 0 < B) (hD : 0 < D) (hP : 0 < P) (hE : 0 ≤ E)
    (h : Sheet.Ready hc hp hq H J e₁ k s₀ E B)
    (hf : BoundedJet (table p hp (box N)) k (2*(2*(2*(2*s₀)))) D f)
    (ho : BoundedJet Ω k (2*(2*s₀)) P (fun x =>
      conditional (Ω).mass (e₀ ∘ Prod.fst) (W₀ ∘ Prod.fst) (f ∘ π₁) x - g (π₀ x.1)))
    {d : ℕ} (hd : d ≤ k) :
    BoundedJet Ω d (order k r d) (2*crossPrice E B D P) (fun x =>
      conditional (table q hq (box N)).mass e₁ V (nextTest hc hp H f) x.2 -
        conditional (Ω).mass (e₁ ∘ Prod.snd) (W₀ ∘ Prod.fst) (g ∘ π₁) x) := by
  exact weaken (cross hc hp hq ht (order_pos _ _ hr) hP.le h hf ho)
    (by unfold crossPrice payment; positivity) hd (order_pos _ _ hr) (order_le _ _ _)

end Advance


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
