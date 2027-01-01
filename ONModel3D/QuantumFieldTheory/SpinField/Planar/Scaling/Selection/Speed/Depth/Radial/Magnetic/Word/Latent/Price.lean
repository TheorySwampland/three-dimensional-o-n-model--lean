module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Latent.Zero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Latent.Determinant

/-! One cutoff price pays both the fourth moment in the strip estimate and the higher moment used for interpolation. -/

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

include hS in
set_option maxHeartbeats 1200000 in
theorem price_bound (hq : Homogeneous q) (hz : P.z = width (extent m t) • u)
    (h : Survey.Sides m t H u F.mass G.mass)
    (hh : ∀ i : Fin (k+1), Paid C q hH (Cross.low H i) (Cross.high_le H i) δ)
    (hu : Consistent U) (he : Reads (entries q S) U s n) (hw : ∀ y, 0 < entries q S y)
    (hb : ∀ {J : Type} [Fintype J] (E₀ : Kernel (↥S → A) J),
      sparseCost E₀.mass U s n x k 4 ≤ H₀)
    (hl : LocalDensity q (order k) D r B Z T) (ha : Projects q (U n) s x (order k) D ε Z T)
    (hv : 0 < v) (hp : v*((k+1:ℝ)*(0+ε)) + 16*(H₀+price D k B)/v^2 ≤ δ^2)
    (hg : 2*r ≤ Cross.gap k H * width (extent m t))
    (hn : ((univ : Finset (Option ↥(box D))).card:ℝ) ≤ M) (hB : fee k B ≤ M)
    {p d A₀ : ℕ} {α β : ℝ} (hα : 0 < α) (ht : (2:ℝ)^(2*p+1)*α ≤ 1)
    (hβ : 0 < β) (hβ₁ : β ≤ 1) (hδ : δ = β^2)
    (hk : (k+1:ℝ) ≤ M) (h₀ : 18 ≤ M) (h₁ : Real.exp 1 ≤ M)
    (h₂ : M^(13*k+9)*β ≤ α^(d+1+2*A₀))
    (h₃ : ∀ {J : Type} [Fintype J] (E₀ : Kernel (↥S → A) J),
      sparseCost E₀.mass U s n x k ((2*p+1)*2) ≤ (α^d)⁻¹) :
    Survey.determinant K a F.mass G.mass U s n x k (p+1) ≤ α^A₀ := by
  have hj := joint hc a hS P hH b F G hq hz
  have hi := hj.initial he h₃
  have hs := step hc a hS P hH b F G hq hz h hh hu he hw hb hl ha hv hp hg hn hB
  rw [hδ] at hs
  rw [noisy_determinant a b F G he]
  exact hi.precise (fun y _ => outcome_nonneg ..) hα ht
    ((hs.bound hβ hβ₁ hk h₀ h₁).trans h₂)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Latent
end
