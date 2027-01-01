module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Random.Decorate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen.Delete

/-! Realize one deleted band by the physical reduced law with its two private observations. -/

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

open Screen.Band (low high)
variable {k : ℕ} {B : Screen.Band} {i : Fin (k+1)}

theorem half (h : Push q r (trim hp hn hL)) (hr : ∀ y, 0 ≤ r y)
    (hm : mix univ r Cross.label Cross.exchange δ)
    (hf : Inner p F.mass) (hg : Outer n G.mass)
    (he : p = low B i) (hd : n = high B i) :
    Nonempty (Screen.Half ((F.pair G).law q) (P.view ∘ Prod.fst) (fun x => x.1.1)
      (fun x => x.2.1) (fun x => x.2.2) P.z R B i δ Y) := by
  subst p n
  obtain ⟨w,hw,hw',hm'⟩ := decorate hp hn hL h hr hm hf hg
  refine ⟨⟨reveal hp hn hL,w,label hn,fun y => y.2.1,fun y => y.2.2,
    recover hp hn hL P ∘ Prod.fst,changePair,hw,?_,rfl,rfl,hw',?_,hm',?_,?_,?_,?_⟩⟩
  · exact funext fun x => (label_read hp hn hL x).symm
  · exact ⟨fun _ _ _ _ _ => rfl,fun _ _ _ _ _ => rfl,
      fun _ _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩
  · exact fun x => recovered_inner hp hn hL P x.1
  · exact fun x => recovered_outer hp hn hL P x.1
  · exact fun x y _ => switch_inner hp hn hL P x.1 y.1
  exact fun x y _ => switch_outer hp hn hL P x.1 y.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Random
end
