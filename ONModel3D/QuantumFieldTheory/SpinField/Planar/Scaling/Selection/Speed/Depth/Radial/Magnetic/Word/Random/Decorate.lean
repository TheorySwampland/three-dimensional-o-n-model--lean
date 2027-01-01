module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Random.Recover

/-! Adjoin the private observations to both the full and reduced histories. They retain their original conditional kernels. -/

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

def reveal (x : X) : Y := (trim hp hn hL x.1,x.2)

def label (y : Y) : Word A L := (Ring.divide A hn).symm (Cross.label y.1)

def changePair : Y → Y → Y :=
  Kernel.flip Cross.exchange (exchange I J)

omit [Fintype A] [Nonempty A] [Fintype I] [Fintype J] in
theorem label_read (x : X) : label hn (reveal hp hn hL x) = x.1.1 := by
  exact (Ring.divide A hn).symm_apply_apply x.1.1

set_option maxHeartbeats 650000 in
theorem decorate (h : Push q r (trim hp hn hL)) (hr : ∀ y, 0 ≤ r y)
    (hm : mix univ r Cross.label Cross.exchange δ)
    (hf : Inner p F.mass) (hg : Outer n G.mass) :
    ∃ w : Y → ℝ, Push ((F.pair G).law q) w (reveal hp hn hL) ∧
      (∀ y, 0 ≤ w y) ∧ mix univ w (label hn) changePair δ := by
  obtain ⟨F',he⟩ := F.lift (hf.reads hp hn hL)
  obtain ⟨G',hd⟩ := G.lift (hg.reads hp hn hL)
  let U : Kernel Ξ I := F'.along near
  let V : Kernel Ξ J := G'.along far
  refine ⟨(U.pair V).law r,Kernel.push h ?_,Kernel.positive _ hr,?_⟩
  · funext x i
    simp only [Kernel.pair,he,hd,Function.comp_apply,U,V,Kernel.along]
  have ht := Random.extend (q := r) (b := Cross.label) (σ := Cross.exchange)
    U V (fun _ _ _ => rfl) (fun _ _ _ => rfl) hm
  exact recode (Ring.divide A hn).symm ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Random
end
