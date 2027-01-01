module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Separation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Latent.Measure

/-! Recover the coefficient of the desired conditional determinant, with no estimate depending on the number of shell words. -/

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
theorem determinant (he : Reads (entries q S) U s n) (x : X) (k p : ℕ) :
    Survey.determinant K a F.mass G.mass U s n x k p =
      ∑ y, outcome q D₁ y * |coeff k ((stage (shell a) (F.along Prod.fst) (G.along Prod.fst) U s n x y).defect 0)|^p := by
  unfold Survey.determinant
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun o _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have hv (y) : (D₁).mass y (o,i,j) = circle K a o y * F.mass y i * G.mass y j := by
    rw [mul_assoc]
    rfl
  unfold Reads at he
  dsimp only
  simp only [Thread.Chain.defect,stage,density,hv,outcome,he]
  rfl

omit [Nonempty A] [MeasurableSingletonClass A] in
theorem noisy_determinant (he : Reads (entries q S) U s n) (x : X) (k p : ℕ) :
    Survey.determinant K a F.mass G.mass U s n x k p =
      ∑ y, outcome q D₀ y * |coeff k ((stage Y (F.along Prod.fst) (G.along Prod.fst) U s n x y).defect 0)|^p :=
  (determinant a F G he x k p).trans
    (cancel (Cross.auxiliary b H) (shell a) F G q U s n x k p).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Latent
end
