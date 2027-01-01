module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Tracks
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Head.Motion

/-! Conjugation transports both the state and the three algebras of a strip increment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer

open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Geometry.Wedge (Motion conjugate conjugate_commutant)
open Refined.Congruence (Transport constant fixed Matched Tracks Twins)
open Refined.Valuation (four Grid edge Strips)
open Refined.Parity (Tested Represents)
open Refined.Refinement (restrict)
open Finset

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {x y Ω : H} {U : Motion H}

theorem reading (U : Motion H) (hx : ‖x‖ = 1) (hv : U Ω = Ω)
    (P : VonNeumannAlgebra H) :
    Corner.Mix.reading (conjugate U P) (U x) Ω = Corner.Mix.reading P x Ω := by
  rw [Corner.Mix.reading_unit ((U.norm_map _).trans hx),Corner.Mix.reading_unit hx]
  simpa only [hv] using Corner.Shape.cost_conjugate U P x Ω

variable {M : Set ℂ → VonNeumannAlgebra H} {A E : Set ℂ} {φ : ℂ → ℂ}

theorem correction (h : Transport M Ω Ω φ A U) (hx : ‖x‖ = 1) (hv : ‖Ω‖ = 1)
    (ha : IsOpen A) (he : IsOpen E) (hi : E ⊆ A) :
    constant M (U x) Ω (φ '' A) (φ '' E) = constant M x Ω A E := by
  have hm := mutualInfo_conjugate U hv (M A).commutant (M E)
  rw [h.vacuum] at hm
  have h₀ := h.read ∅ (Set.empty_subset _) isOpen_empty
  rw [Set.image_empty] at h₀
  have h₁ := reading U hx h.vacuum (M ∅)
  rw [← h₀] at h₁
  rw [constant,constant,← h.remove Set.Subset.rfl hi,h.read _ Set.sdiff_subset
    (ha.sdiff isClosed_closure),h.read _ hi he,h.read _ Set.Subset.rfl ha,Congruence.fixed,Congruence.fixed,
    conjugate_commutant,mutualInfo_conjugate U hx,hm,reading U hx h.vacuum,
    reading U hx h.vacuum,reading U hx h.vacuum,h₁]

variable {ι ι' : Type*} [DecidableEq ι] [DecidableEq ι']
    {D : Finset ι → VonNeumannAlgebra H} {N : Finset ι' → VonNeumannAlgebra H}
    {R : Finset ι → Finset ι' → Prop} {S O : Finset ι} {S' O' : Finset ι'}
    {f : Finset ι → ℝ} {f' : Finset ι' → ℝ}
    {w : ι → ι → Prop} {w' : ι' → ι' → Prop}

theorem increment (m : Twins R U D N O O') (hv : U Ω = Ω) (nx : ‖x‖ = 1) (nv : ‖Ω‖ = 1)
    {A B : Finset ι} {A' B' : Finset ι'} (hs : R S S') (ha : R A A') (hb : R B B')
    (ht : Represents D x Ω f S A B) (ht' : Represents N (U x) Ω f' S' A' B') :
    four f S A B = four f' S' A' B' := by
  rw [ht,ht']
  simp only [Parity.changeAt,Valuation.observed,four,Parity.cost,m.read hs,m.read ha,
    m.read (m.union hs ha),m.read (m.union hs hb),m.read (m.union (m.union hs ha) hb),
    reading U nx hv,chargeAt_conjugate U nx,chargeAt_fixed U nv hv]

variable [Fintype ι] [Fintype ι'] (m : Twins R U D N O O') (hv : U Ω = Ω)
    (t : Tested D x Ω w f) (t' : Tested N (U x) Ω w' f')
include m hv t t'

theorem matched {a : Strips ι} {a' : Strips ι'} (h : Tracks R a a') (g : a.gap w)
    (g' : a'.gap w') : Matched R a a' f f' := by
  refine ⟨h.last,fun hs k => m.level h hs k,fun hs k =>
    m.union (m.level h hs k) (m.level h hs (k+1)),fun {T T'} hs k => ?_⟩
  exact increment m hv t.unit t.base.vacuum.unit (m.level h hs k) (h.below hs k)
    (m.level h hs (k+1)) (t.reads (a.cut k g (S := T) (fun _ _ => trivial) trivial)).1
    (t'.reads (a'.cut k g' (S := T') (fun _ _ => trivial) trivial)).1

theorem transfer {p : Grid ι} {p' : Grid ι'} (hs : R S S')
    (hp : ∀ i j, p.separated i j → w i j) (hp' : ∀ i j, p'.separated i j → w' i j)
    (h₁ : Tracks R p.x p'.x) (h₂ : Tracks R p.y p'.y) (h₃ : Tracks R p.z p'.z) :
    edge (p.energy (restrict O f)) S = edge (p'.energy (restrict O' f')) S' := by
  have h := (Restricted.of_tested t (O \ ∅)).edge_trim hp (empty_subset S) (m.inside hs).1
  have h' := (Restricted.of_tested t' (O' \ ∅)).edge_trim hp' (empty_subset S') (m.inside hs).2
  rw [sdiff_empty,sdiff_empty] at h h'
  have e {T T'} (ht : R T T') : p.energy f T = p'.energy f' T' :=
    Matched.energy
      (matched m hv t t' h₁ (Refinement.gap_x p hp) (Refinement.gap_x p' hp'))
      (matched m hv t t' h₂ (Refinement.gap_y p hp) (Refinement.gap_y p' hp'))
      (matched m hv t t' h₃ (Refinement.gap_z p hp) (Refinement.gap_z p' hp')) ht
  rw [h,h']
  simp only [four,empty_union,union_sdiff_of_subset (m.inside hs).1,
    union_sdiff_of_subset (m.inside hs).2,e hs,e m.outer,e m.empty,e (m.minus m.outer hs)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer
end
