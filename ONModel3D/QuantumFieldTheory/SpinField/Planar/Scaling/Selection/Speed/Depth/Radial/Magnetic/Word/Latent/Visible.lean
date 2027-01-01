module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Latent.History

/-! The translated supports in the two-side input give inner and outer readings at every admissible deletion. -/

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

omit [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem visible (hz : P.z = width (extent m t) • u)
    (h : Survey.Sides m t H u F.mass G.mass) :
    Cross.Inner (H/2) (U₀).mass ∧ Cross.Outer H (V₀).mass := by
  have he : center 0 (extent m t) u = P.z := by simp only [center,zero_add,hz]
  constructor
  · intro x y hxy
    refine h.inside _ _ fun i hi => ?_
    rw [he] at hi
    exact hxy ⟨i.val-P.z,P.covers i.val (Critical.Cut.box_subset
      (by omega : 2*D ≤ 4*D) (hS i.property))⟩ hi
  intro x y _ hxy
  refine h.outside _ _ fun i hi => ?_
  rw [he] at hi
  exact hxy ⟨i.val-P.z,P.covers i.val (Critical.Cut.box_subset
    (by omega : 2*D ≤ 4*D) (hS i.property))⟩ hi

omit [MeasurableSingletonClass A] [Nonempty A] in
theorem nonneg : ∀ x, 0 ≤ W₀ x := by
  apply Kernel.positive
  exact fun x => mul_nonneg MeasureTheory.measureReal_nonneg
    ((transition (Ring.hide b (H/2) R) (extract hH x.2)).positive x.1).le

omit [Nonempty A] in
theorem sheet (hq : Homogeneous q) :
    Push W₀ (entries q (box (4*D))) (P.view ∘ Prod.fst) := by
  intro g
  exact (((U₀).pair V₀).first Q (g ∘ P.view)).trans (Cross.view_push P _ hq hH g)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Latent
end
