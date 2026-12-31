module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Matched
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Window.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Reading.Invariant

/-! A relation on the two sets of cell indices records only
the measured union of their cells. Preservation of all sublevel
sets is sufficient for covariance of the restricted edge. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence

open Finset
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open Refined.Valuation (Strips Grid Cut four edge)
open Refined.Parity (Tested Represents)
open Refined.Refinement (restrict ignores_restrict)
open Corner.Shape (reading_fixed)

variable {ι ι' : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq ι'] [Fintype ι']
    {a : Strips ι} {a' : Strips ι'} {p : Grid ι} {p' : Grid ι'}
    {f : Finset ι → ℝ} {f' : Finset ι' → ℝ}
    {S O : Finset ι} {S' O' : Finset ι'}
    {R : Finset ι → Finset ι' → Prop}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Finset ι → VonNeumannAlgebra H} {N : Finset ι' → VonNeumannAlgebra H}
    {x Ω : H} {U : Motion H} {w : ι → ι → Prop} {w' : ι' → ι' → Prop}

structure Twins (R : Finset ι → Finset ι' → Prop) (U : Motion H)
    (M : Finset ι → VonNeumannAlgebra H) (N : Finset ι' → VonNeumannAlgebra H)
    (O : Finset ι) (O' : Finset ι') : Prop where
  empty : R ∅ ∅
  outer : R O O'
  inside : ∀ {S S'}, R S S' → S ⊆ O ∧ S' ⊆ O'
  minus : ∀ {S S' T T'}, R S S' → R T T' → R (S \ T) (S' \ T')
  union : ∀ {S S' T T'}, R S S' → R T T' → R (S ∪ T) (S' ∪ T')
  read : ∀ {S S'}, R S S' → N S' = conjugate U (M S)

structure Tracks (R : Finset ι → Finset ι' → Prop)
    (a : Strips ι) (a' : Strips ι') : Prop where
  last : a.last = a'.last
  below : ∀ {S S'}, R S S' → ∀ k, R (a.below k S) (a'.below k S')

omit [Fintype ι] in
theorem level_eq (a : Strips ι) (k : ℕ) (S : Finset ι) :
    a.level k S = a.below (k+1) S \ a.below k S := by
  ext i
  simp only [Strips.below,Strips.level,mem_sdiff,mem_filter]
  by_cases hi : i ∈ S
  · simp only [hi,true_and]; omega
  simp [hi]

namespace Twins

variable (m : Twins R U M N O O')
include m

omit [Fintype ι] [Fintype ι'] in
theorem level (h : Tracks R a a') (hs : R S S') (k : ℕ) :
    R (a.level k S) (a'.level k S') := by
  rw [level_eq,level_eq]
  exact m.minus (h.below hs _) (h.below hs _)

omit [Fintype ι] [Fintype ι'] in
theorem price (hx : U x = x) (hv : U Ω = Ω) (nx : ‖x‖ = 1) (nv : ‖Ω‖ = 1)
    {A B : Finset ι} {A' B' : Finset ι'} (hs : R S S') (ha : R A A') (hb : R B B')
    (ht : Represents M x Ω f S A B) (ht' : Represents N x Ω f' S' A' B') :
    four f S A B = four f' S' A' B' := by
  rw [ht,ht']
  simp only [Parity.changeAt,Valuation.observed,four,Parity.cost,m.read hs,m.read ha,
    m.read (m.union hs ha),m.read (m.union hs hb),m.read (m.union (m.union hs ha) hb),
    reading_fixed U hx hv,chargeAt_fixed U nx hx,chargeAt_fixed U nv hv]

variable (hx : U x = x) (hv : U Ω = Ω) (t : Tested M x Ω w f) (t' : Tested N x Ω w' f')
include hx hv t t'

theorem matched (h : Tracks R a a') (g : a.gap w) (g' : a'.gap w') :
    Matched R a a' f f' := by
  refine ⟨h.last,fun hs k => m.level h hs k,fun hs k =>
    m.union (m.level h hs k) (m.level h hs (k+1)),fun {T T'} hs k => ?_⟩
  exact m.price hx hv t.unit t.base.vacuum.unit (m.level h hs k) (h.below hs k)
    (m.level h hs (k+1)) (t.reads (a.cut k g (S := T) (fun _ _ => trivial) trivial)).1
    (t'.reads (a'.cut k g' (S := T') (fun _ _ => trivial) trivial)).1

theorem transfer (hs : R S S') (hp : ∀ i j, p.separated i j → w i j)
    (hp' : ∀ i j, p'.separated i j → w' i j)
    (h₁ : Tracks R p.x p'.x) (h₂ : Tracks R p.y p'.y) (h₃ : Tracks R p.z p'.z) :
    edge (p.energy (restrict O f)) S = edge (p'.energy (restrict O' f')) S' := by
  have h := (Cap.Restricted.of_tested t (O \ ∅)).edge_trim hp (empty_subset S) (m.inside hs).1
  have h' := (Cap.Restricted.of_tested t' (O' \ ∅)).edge_trim hp' (empty_subset S') (m.inside hs).2
  rw [sdiff_empty,sdiff_empty] at h h'
  have e {T T'} (ht : R T T') : p.energy f T = p'.energy f' T' :=
    Matched.energy
      (m.matched hx hv t t' h₁ (Refinement.gap_x p hp) (Refinement.gap_x p' hp'))
      (m.matched hx hv t t' h₂ (Refinement.gap_y p hp) (Refinement.gap_y p' hp'))
      (m.matched hx hv t t' h₃ (Refinement.gap_z p hp) (Refinement.gap_z p' hp')) ht
  rw [h,h']
  simp only [four,empty_union,union_sdiff_of_subset (m.inside hs).1,
    union_sdiff_of_subset (m.inside hs).2,e hs,e m.outer,e m.empty,e (m.minus m.outer hs)]

end Twins
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence
