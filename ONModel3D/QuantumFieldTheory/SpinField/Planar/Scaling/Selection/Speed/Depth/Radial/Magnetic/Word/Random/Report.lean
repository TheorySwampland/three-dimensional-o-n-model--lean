module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Random.Decorate

/-! The same exchange also gives the zero-degree comparison on the measured triple. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Random

open Critical Finset WordJet
open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter (Word)
open Magnetic.Word.Cross (Full Reduced Inner Outer Place near far trim Push)
open Magnetic.Word.Survey (Sheet)
open scoped Classical

variable {A : Type} [Fintype A] [Nonempty A] {D R p n L N : ℕ}
    (hp : p ≤ n) (hn : n ≤ L) (hL : L ≤ N) (P : Place D L N R)
local notation "Ω" => Full A A R L N
local notation "Ξ" => Reduced A A R p n L N

variable {I J : Type} [Fintype I] [Fintype J]
    {F : Kernel (Full A A R L N) I} {G : Kernel (Full A A R L N) J}
    {q : Full A A R L N → ℝ} {r : Reduced A A R p n L N → ℝ} {δ : ℝ}

local notation "X" => Ω × I × J
local notation "Y" => Ξ × I × J

open WordJet.Shield (mix)

def report (x : X) := (x.1.1,x.2)

theorem convert_mix (h : Push q r (trim hp hn hL)) (hr : ∀ y, 0 ≤ r y)
    (hm : mix univ r Cross.label Cross.exchange δ)
    (hf : Inner p F.mass) (hg : Outer n G.mass)
    {Z : Type} [Fintype Z] (e : Word A L ≃ Z)
    {d : Z × I × J → ℝ} (hd : Push ((F.pair G).law q) d (fun x => (e x.1.1,x.2))) :
    mix univ d Prod.fst Ring.swap δ := by
  obtain ⟨w,hw,hw',hm'⟩ := decorate hp hn hL h hr hm hf hg
  have hu : Push w d (fun y => (e (label hn y),y.2.1,y.2.2)) := by
    intro g
    rw [← hw (fun y => g (e (label hn y),y.2.1,y.2.2)),← hd g]
    exact sum_congr rfl fun x _ => by rw [label_read]; rfl
  exact swap_mix (b := e ∘ label hn) (u := fun y => y.2.1) (v := fun y => y.2.2)
    hu (recode e hm') (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Random
end
