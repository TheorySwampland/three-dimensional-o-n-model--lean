module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Latent.Measure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Random.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Independence

/-! Compute the variation for the unmasked ring in terms of the actual cylinder probabilities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Latent

open Critical Reference Finset WordJet
open Recovery.Layer.Band.Tree (combine extent power extra extract)
open Recovery.Letter (Word)
open Meet.Erase (inputs rows)
open Meet.Reading (project)
open Meet.Separation (Outside transition)
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open Magnetic.Word.Survey (Sheet ring circle position)
open Magnetic.Word.Cross (Place Full Push)
open Magnetic.Word.Random (Kernel)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {m t H N D : ℕ}
    {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
    {u : Site} {S : Finset Site} (a : inputs K (ring u H) t ⊆ S)
    (hS : S ⊆ box (2*D)) (P : Place D H N (extent m t)) (hH : H ≤ N)
    (b : Law A)

local notation "Ω" => Full A A (extent m t) H N
local notation "R" => power (Meet.Terminal.rule hc) t
local notation "E" => Equiv.trans (Ring.divide A (Nat.div_le_self H 2))
  (Equiv.prodCongr (Equiv.refl _) (Equiv.symm (position (A := A) u H)))

variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] {q : Letters A}
local notation "Q" => Cross.actual (Ring.hide b (H/2) R) q.toMeasure hH
local notation "Y" => noisy (Cross.auxiliary b H) (shell a)

variable (F : Kernel (↥S → A) I) (G : Kernel (↥S → A) J)
local notation "U₀" => side hS P F
local notation "V₀" => side hS P G
local notation "W₀" => Kernel.law (Kernel.pair U₀ V₀) Q

open Magnetic.Word.Screen (Band Half)
open Magnetic.Word.Random (Paid)
variable {k : ℕ} {δ : ℝ}
local notation "C" => Ring.hide b (H/2) R
local notation "D₀" => triple Y (F.along Prod.fst) (G.along Prod.fst)
local notation "L₀" => Screen.Band.mk 0 H

open Magnetic.Word.Probe (Reads)
open Magnetic.Word.Survey (privateLaw sparseCost LocalDensity Projects)
open Screen (order fee price)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s : ℕ} {n : ℤ} {x : X}
    {Z : Sheet D A → Direction} {T : ↥(box D) → Sheet D A → Direction}
    {M H₀ B ε v : ℝ} {r : ℕ}
local notation "W₁" => stage Y (F.along Prod.fst) (G.along Prod.fst) U s n x

open PowerSeries
local notation "D₁" => triple (shell a) (F.along Prod.fst) (G.along Prod.fst)
local notation "W₂" => stage (shell a) (F.along Prod.fst) (G.along Prod.fst) U s n x

omit [Nonempty A] [MeasurableSingletonClass A] in
theorem zero (he : Reads (entries q S) U s n)
    (hm : Shield.mix univ (outcome q D₁) Prod.fst Ring.swap δ) :
    Survey.shellVariation K a F.mass G.mass U s n ≤ δ := by
  have h := Random.variation (outcome q D₁) (outcome_nonneg _ _) hm
  unfold Survey.shellVariation
  refine le_trans (le_of_eq ?_) h
  let w := outcome q D₁
  have hl (o i) : Random.left w o i =
      ∑ y, entries q S y * (circle K a o y * F.mass y i) := by
    unfold Random.left w outcome
    rw [sum_comm]
    simp only [triple,add,Kernel.pair,Kernel.along,shell,Function.comp_apply,← mul_sum,G.one,
      mul_one]
  have hr (o j) : Random.right w o j =
      ∑ y, entries q S y * (circle K a o y * G.mass y j) := by
    unfold Random.right w outcome
    rw [sum_comm]
    simp only [triple,add,Kernel.pair,Kernel.along,shell,Function.comp_apply,← mul_sum,← sum_mul,
      F.one,one_mul]
  have hb (o) : Cross.base w Prod.fst o = ∑ y, entries q S y * circle K a o y := by
    rw [Cross.base_prod,Fintype.sum_prod_type]
    change ∑ i, Random.left w o i = _
    simp_rw [hl]
    rw [sum_comm]
    simp only [← mul_sum,F.one,mul_one]
  refine sum_congr rfl fun o _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  change _ = |w (o,i,j) - Random.right w o j * Random.left w o i / Cross.base w Prod.fst o|
  unfold Reads at he
  simp only [hl,hr,hb,he]
  simp only [w,outcome,triple,add,Kernel.pair,Kernel.along,shell,Function.comp_apply,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Latent
end
