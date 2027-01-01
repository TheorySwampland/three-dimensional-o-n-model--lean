module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Random.Recode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Random.Report
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross.Mix

/-! Supply every annulus with its own prepared physical carrier, without any restriction on the private observation spaces. -/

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

open UniqueCFT.Report (Law)
open Screen.Band (low high)
variable {k : ℕ} {B : Screen.Band} {i : Fin (k+1)}

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {K : Site → Word A R → Law A} {z : Reference.Letters A}

def Paid (K : Site → Word A R → Law A) (z : Reference.Letters A) (hL : L ≤ N)
    (p : ℕ) (hn : n ≤ L) (δ : ℝ) :=
  mix univ (Cross.reduced K z.toMeasure p hn hL) Cross.label Cross.exchange δ

omit [Nonempty A] in
theorem reduced_nonneg (p : ℕ) (hn : n ≤ L) (hL : L ≤ N) :
    ∀ y, 0 ≤ Cross.reduced K z.toMeasure p hn hL y :=
  fun y => mul_nonneg MeasureTheory.measureReal_nonneg
    ((Cross.later K hn hL y.1.1 y.1.2.2).positive y.2).le

variable {Z : Type} (e : Word A L ≃ Z)

include hp in
theorem ready (hf : Inner p F.mass) (hg : Outer n G.mass)
    (hk : Paid K z hL p hn δ) (he : p = low B i) (hd : n = high B i) :
    ∃ (Ψ : Type) (_ : Fintype Ψ),
      Nonempty (Screen.Half ((F.pair G).law (Cross.actual K z.toMeasure hL)) (P.view ∘ Prod.fst)
        (fun x => e x.1.1) (fun x => x.2.1) (fun x => x.2.2) P.z R B i δ Ψ) := by
  obtain ⟨a⟩ := half hp hn hL P (Cross.panel_push K z.toMeasure hp hn hL)
    (reduced_nonneg p hn hL) hk hf hg he hd
  exact ⟨_,_,⟨relabel e a⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Random
end
