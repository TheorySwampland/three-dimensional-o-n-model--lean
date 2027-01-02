module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Swap.Guard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Move
import Mathlib.Tactic.Ring

/-! Paired annular subsets have identical projected increments. Exchanging the two parts of the edge leaves their four-term combination unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Swap

open Finset
open Refined.Valuation (Grid Strips four edge)
open Refined.Congruence (Twins Tracks Matched)
open UniqueCFT.Geometry.Wedge (Motion)

variable {ι ι' : Type*} [DecidableEq ι] [DecidableEq ι'] [Fintype ι] [Fintype ι']
    {R : Finset ι → Finset ι' → Prop} {O S T : Finset ι} {O' S' T' : Finset ι'}
    {a : Strips ι} {a' : Strips ι'} {p : Grid ι} {p' : Grid ι'}
    {f : Finset ι → ℝ} {f' : Finset ι' → ℝ}
    {w : ι → ι → Prop} {w' : ι' → ι' → Prop}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Finset ι → VonNeumannAlgebra H} {N : Finset ι' → VonNeumannAlgebra H}
    {x Ω : H} {U : Motion H}
    (m : Twins R U D N O O') (hv : U Ω = Ω)
    (t : Restricted D x Ω w O f) (t' : Restricted N (U x) Ω w' O' f')

include m hv t t'

theorem matched (h : Tracks R a a') (g : a.gap (limited w O))
    (g' : a'.gap (limited w' O')) : Matched R a a' f f' := by
  refine ⟨h.last,fun hs k => m.level h hs k,fun hs k =>
    m.union (m.level h hs k) (m.level h hs (k+1)),fun {T T'} hs k => ?_⟩
  have h₁ := a.cut k g (ok := (· ⊆ O)) (fun hh h' => h'.trans hh) (m.inside hs).1
  have h₂ := a'.cut k g' (ok := (· ⊆ O')) (fun hh h' => h'.trans hh) (m.inside hs).2
  exact increment m hv t.unit t.base.vacuum.unit (m.level h hs k) (h.below hs k)
    (m.level h hs (k+1)) (t.reads (release h₁)).1 (t'.reads (release h₂)).1

theorem transfer (hs : R S T') (ht : R T S')
    (hp : ∀ i j, p.separated i j → limited w O i j)
    (hp' : ∀ i j, p'.separated i j → limited w' O' i j)
    (h₁ : Tracks R p.x p'.x) (h₂ : Tracks R p.y p'.y) (h₃ : Tracks R p.z p'.z) :
    four (p.energy f) ∅ S T = four (p'.energy f') ∅ S' T' := by
  have e {A A'} (ha : R A A') : p.energy f A = p'.energy f' A' :=
    Matched.energy
      (matched m hv t t' h₁ (Refinement.gap_x p hp) (Refinement.gap_x p' hp'))
      (matched m hv t t' h₂ (Refinement.gap_y p hp) (Refinement.gap_y p' hp'))
      (matched m hv t t' h₃ (Refinement.gap_z p hp) (Refinement.gap_z p' hp')) ha
  simp only [four,empty_union,e hs,e ht,e m.empty,e (m.union hs ht),union_comm T' S']
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Swap
end
