module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Radial.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Radial.Operator


/-! Lift the marked renewal from atomic diagrams to arbitrary
normal masses. The determining tests need not be norm dense. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Radial

open Network.Flow Module Finset
open scoped Classical

variable {κ J V X ι : Type} [CommRing J] [Algebra ℝ J] [AddCommGroup V] [Module J V]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι]
    {e : Basis ι ℝ (κ → J)} {a : Mark.Chain κ J V}
    {row : ι → X →L[ℝ] ℝ} {col : ι → X}
    {arm sh : ℕ → X →L[ℝ] X} {L : X →L[ℝ] ℝ} {x : X}


variable {Ω : Type} {vertex : Ω → X} {laws : Submodule ℝ (X →L[ℝ] ℝ)} {reads : Set (X →L[ℝ] ℝ)}

def emission (row : ι → X →L[ℝ] ℝ) (col : ι → X) (arm sh : ℕ → X →L[ℝ] X)
    (L : X →L[ℝ] ℝ) (n : ℕ) : X →L[ℝ] ℝ :=
  L.comp (sh (n+1)) - (L.comp (arm n) +
    ∑ k ∈ Finset.range n, ∑ i, L (arm k (col i)) • (row i).comp (sh (n-k)))

theorem emission_apply (x : X) (n : ℕ) :
    emission row col arm sh L n x =
      L (sh (n+1) x) - (L (arm n x) +
      ∑ k ∈ Finset.range n, ∑ i, row i (sh (n-k) x) * L (arm k (col i))) := by
  simp only [emission,_root_.sub_apply,_root_.add_apply,_root_.sum_apply,_root_.smul_apply,
    ContinuousLinearMap.comp_apply,smul_eq_mul,mul_comm]

structure Constructor (e : Basis ι ℝ (κ → J)) (a : Mark.Chain κ J V)
    (row : ι → X →L[ℝ] ℝ) (col : ι → X) (arm sh : ℕ → X →L[ℝ] X)
    (vertex : Ω → X) (laws : Submodule ℝ (X →L[ℝ] ℝ)) (reads : Set (X →L[ℝ] ℝ)) : Prop where
  fast : Radial.fast arm
  separates : ∀ U ∈ laws, (∀ i, U (vertex i) = 0) → U = 0
  inside : reads ⊆ (laws : Set (X →L[ℝ] ℝ))
  rows : ∀ i, row i ∈ laws
  null : ∀ i x, (∀ U ∈ reads, U x = 0) → row i x = 0
  pull : ∀ U ∈ laws, ∀ n, U.comp (arm n) ∈ laws
  small : ∀ U ∈ laws, ∀ n, U.comp (sh n) ∈ laws
  agrees : ∀ U ∈ reads, ∀ i, Nonempty (Observation e a row col arm sh U (vertex i))

namespace Constructor

variable (C : Constructor e a row col arm sh vertex laws reads)

include C in
theorem vanishes (hL : L ∈ reads) (n : ℕ) : emission row col arm sh L n = 0 := by
  refine C.separates _ (laws.sub_mem (C.small L (C.inside hL) _)
    (laws.add_mem (C.pull L (C.inside hL) _) (laws.sum_mem fun k _ =>
      laws.sum_mem fun i _ => laws.smul_mem _ (C.small _ (C.rows i) _)))) ?_
  intro i
  obtain ⟨h⟩ := C.agrees L hL i
  rw [emission_apply,h.renew,sub_self]

def operator : Operator ι X where
  column := col
  row := row
  arm := arm
  shrink := sh
  free := ⨅ U : ↥reads, U.val.ker
  kill i x hx := C.null i x (fun U hU => (Submodule.mem_iInf _).mp hx ⟨U,hU⟩)
  decay := C.fast
  renewal x n := by
    refine (Submodule.mem_iInf _).mpr fun U => ?_
    have ht := congrArg (fun f : X →L[ℝ] ℝ => f x) (C.vanishes U.property n)
    change emission _ _ _ _ _ _ x = 0 at ht
    rw [LinearMap.mem_ker]
    change U.val _ = 0
    simp only [map_sub,map_add,map_sum,map_smul,smul_eq_mul]
    rwa [emission_apply] at ht

end Constructor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Radial
end
