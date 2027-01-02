module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Raw.Point
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Multiply the normalized parent reports by evaluating one private block on the exact product of its distinct sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Raw

open Critical Finset WordJet PowerSeries Reference Network
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Network.Flow.Mark (Book)
open Stress.Insertion.Radial (Word)
open Layout (point mark mesh height)
open Compare (fine coarse fineRead coarseRead fineSite coarseSite)
open TreeJet (Kernel Model report)
open Exchange.Lift (view)
open scoped Classical

set_option maxRecDepth 4096
set_option maxHeartbeats 1900000

variable {A X κ : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m N j B n i D k l : ℕ} {p : Site} {R ρ τ r : Spacing} {K : Channel (width m) A}
    {F : Flow.Frame κ} {b : Book κ} {ε : ℝ}
    {E : ℤ → Expansion ℕ A X} {s : ℕ} {x : X} {lab : Fin 2 → A → ℝ}


open TreeJet.Entry (sample support)
open Exchange.Lift (single at_site)
open Meet.Reading (project)

variable [Nonempty A] {I : Type} [Fintype I] {S T : Finset Site}

theorem block (z : I → Site) (hs : ∀ i, z i ∈ S)
    (ht : ∀ i, support K (single (z i)) ⊆ T)
    (hd : Pairwise fun i j => Disjoint ({z i} : Finset Site) {z j})
    (g : I → A → ℝ) (v : I → Direction) (y : Site → A) :
    (∏ i, report (sample K (single (z i)) (ht i))
      (at_site (z i) (fun a => C (g i a)*v i))) (view T y) =
      C ((K.block S (view (K.support S) y)).mean
        (fun a => ∏ i, g i (a ⟨z i,hs i⟩))) * ∏ i, v i := by
  rw [Finset.prod_apply]
  simp_rw [one]
  rw [Finset.prod_mul_distrib,← map_prod]
  refine congrArg (fun c : ℝ => C c * ∏ i, v i) ?_
  exact (Survey.History.factor K (view (K.support S) y)
    (fun i => {z i}) (fun i => singleton_subset_iff.mpr (hs i)) hd
    (fun i a => g i (a ⟨z i,mem_singleton_self _⟩)) univ).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Raw
end
