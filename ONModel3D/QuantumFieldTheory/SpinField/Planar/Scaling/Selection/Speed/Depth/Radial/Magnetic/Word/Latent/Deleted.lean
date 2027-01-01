module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Latent.Visible
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Random.Ready

/-! Every assigned strip yields a physical deletion, with the same coarse shell and private sides. -/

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

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem moves (hz : P.z = width (extent m t) • u)
    (h : Survey.Sides m t H u F.mass G.mass)
    {p n : ℕ} (hp : H/2 ≤ p) (hn : n ≤ H) :
    Cross.Inner p (U₀).mass ∧ Cross.Outer n (V₀).mass := by
  obtain ⟨hi,ho⟩ := visible hS P F G hz h
  refine ⟨fun x y hxy => hi x y fun i hh => hxy i ?_,
    fun x y he hxy => ho x y he fun i hh => hxy i ?_⟩
  · exact Critical.Cut.box_subset (Nat.add_le_add_right (Nat.mul_le_mul_right _ hp) _) hh
  exact fun hx => hh (Critical.Cut.box_subset
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) _) hx)

theorem deleted (hz : P.z = width (extent m t) • u)
    (h : Survey.Sides m t H u F.mass G.mass) (i : Fin (k+1))
    (hh : Paid C q hH (Cross.low H i) (Cross.high_le H i) δ) :
    ∃ (Ψ : Type) (_ : Fintype Ψ),
      Nonempty (Half W₀ (P.view ∘ Prod.fst) (fun x => E x.1.1)
        (fun x => x.2.1) (fun x => x.2.2) P.z (extent m t) L₀ i δ Ψ) := by
  obtain ⟨hi,ho⟩ := moves hS P F G hz h (Cross.low_le H i) (Cross.high_le H i)
  exact Random.ready (Nat.le_add_right ..) (Cross.high_le H i) hH P E hi ho hh
    (Nat.zero_add _).symm (Nat.zero_add _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Latent
end
