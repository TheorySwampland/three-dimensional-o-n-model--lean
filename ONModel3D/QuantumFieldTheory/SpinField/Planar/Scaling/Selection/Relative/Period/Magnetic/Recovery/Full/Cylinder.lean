module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Combined
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Order

/-! Read a cylinder in either support cube and on its canonical placement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full

open Network Network.Flow Finset
open Slot (Mass point)
open Placement (Layout)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Initial.Place (Invariant act compose)
open Recovery.Local (letter multiply)
open Seed (frameAt OnGrid resize)
open MvPowerSeries
open scoped Classical

variable {κ ι A : Type} {F : Network.Flow.Frame κ} {q u d : ℝ} {k n : ℕ} {η : Wide}
    {P : Probes n F u} {R : Family → Jet ℂ n}
    (p : Chart η P R) (hr : Invariant F R) (hA : 1 ≤ F.protect) (hq : q < 1/2)

variable [Fintype ι] [DecidableEq ι] {Z : ι → MvPowerSeries ι ℝ} {M : ℕ}
    (hn : n ≤ M) (ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n)
    (hu : u < 1/2) (o : F.Tables) {y : (ι → ℝ) → Table.Map F.Tone}
    (hy : AnalyticAt ℝ y 0)

open Magnetic.Germ (specialize formal)
local notation "P₀" => exteriorRead hn ψ hA hu η o y

include hy

def outside (h : q ≤ u) (L : Layout F q q k) : Layout F q u k where
  center := L.center
  scale := L.scale
  period := L.period
  small := L.small
  inside i := (L.inside i).trans h
  apart := L.apart

theorem outside_read (h : q ≤ u) (L : Layout F q q k) (X : Fin k → Values n (Mass F q)) :
    pair (P₀ Placement.empty) (multiply n ((outside h L).product η hA hq) X) =
      Local.read (multiply n (L.product η hA hq) X) (Local.openTest hn ψ hA hq η o y) := by
  rw [← read_empty hA hq η o hn ψ hy,test_product,test_product]
  refine sum_congr rfl fun σ _ => congrArg (· * Local.factor σ) ?_
  have ha (v : ℝ) (hv : v < 1/2) :=
    (Slot.pairing_analytic hA hv η Placement.empty o _).comp hy
  rw [← widen_product h η hA L (outside h L) rfl rfl hq,exteriorRead,exteriorRead,
    test_expand hn ψ (ha u hu),test_expand hn ψ (ha q hq)]
  simp only [Function.comp_apply,widen_read h η hA hq hu o Placement.empty]

variable [Fintype A] (hp : 0 < u) {U : Table.Map F.Tone → A → Mass F u}
    (hU : AnalyticAt ℝ (U ∘ y) 0)
include hU

theorem cylinder_read (D : Finset Site) (z : ↥D → A) :
    pair (P₀ Placement.empty)
      (multiply n ((Cylinder.layout F D hp hu).product η hA hu)
        (fun i => letter (expand hn ψ (U ∘ y)) (z (D.equivFin.symm i)))) =
      specialize ψ (formal (Cylinder.observation hA hp hu η o U ⟨D,z⟩ ∘ y)) := by
  let L := (Cylinder.layout F D hp hu).product η hA hu
  let x := fun i t => (U ∘ y) t (z (D.equivFin.symm i))
  have ha (i) : AnalyticAt ℝ (x i) 0 := Step.letter_analytic hU _
  have he : (fun i => letter (expand hn ψ (U ∘ y)) (z (D.equivFin.symm i))) =
      fun i => expand hn ψ (x i) := funext fun i => (expand_letter hn ψ hU _).symm
  rw [he,Local.multiply_expand hn ψ L x ha,
    read_expand hn ψ hA hu η o y hy Placement.empty (v := fun z => L (fun i => x i z))
      (L.analyticAt.comp (AnalyticAt.pi ha)),
    pairing_empty]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full
end
