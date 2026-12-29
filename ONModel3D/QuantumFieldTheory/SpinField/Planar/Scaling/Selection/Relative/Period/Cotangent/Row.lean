module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Cotangent.Chain

/-! Differentiate before imposing the stationary equations. A value
can have several derivative rows on the quotient. They all give
the same scalar after contraction with the intrinsic arc velocity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Cotangent

open Terminal Measured MvPowerSeries
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read read_kill read_surjective residue_read)

variable {ι : Type} {F : ι → MvPowerSeries ι ℝ} {M n : ℕ}

def HasRow (F : ι → MvPowerSeries ι ℝ) (M : ℕ) (x : QuotientRing ι F M)
    (u : ι → QuotientRing ι F M) : Prop :=
  ∃ p : MvPowerSeries ι ℝ, read F M p = x ∧ ∀ i, read F M (pderiv i p) = u i

namespace HasRow

variable {x y : QuotientRing ι F M} {u v : ι → QuotientRing ι F M}

theorem add (hx : HasRow F M x u) (hy : HasRow F M y v) :
    HasRow F M (x+y) (fun i => u i + v i) := by
  obtain ⟨p,rfl,hp⟩ := hx
  obtain ⟨q,rfl,hq⟩ := hy
  exact ⟨p+q,map_add _ _ _,fun i => by rw [map_add,map_add,hp,hq]⟩

theorem mul (hx : HasRow F M x u) (hy : HasRow F M y v) :
    HasRow F M (x*y) (fun i => x * v i + y * u i) := by
  obtain ⟨p,rfl,hp⟩ := hx
  obtain ⟨q,rfl,hq⟩ := hy
  refine ⟨p*q,map_mul _ _ _,fun i => ?_⟩
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,hp,hq]

theorem sum {κ : Type*} (s : Finset κ) {X : κ → QuotientRing ι F M}
    {U : κ → ι → QuotientRing ι F M} (h : ∀ k, HasRow F M (X k) (U k)) :
    HasRow F M (∑ k ∈ s, X k) (fun i => ∑ k ∈ s, U k i) := by
  choose p hp hq using h
  refine ⟨∑ k ∈ s, p k,by simp only [map_sum,hp],fun i => ?_⟩
  simp only [map_sum,hq]

theorem relation (a : QuotientRing ι F M) (k : ι) :
    HasRow F M 0 (fun i => a * read F M (pderiv i (F k))) := by
  obtain ⟨p,rfl⟩ := read_surjective F M a
  refine ⟨p * F k,by rw [map_mul,read_kill,mul_zero],fun i => ?_⟩
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,read_kill,
    zero_mul,add_zero]

theorem coordinate [DecidableEq ι] (j : ι) :
    HasRow F M (read F M (X j)) (fun i => if i = j then 1 else 0) := by
  refine ⟨X j,rfl,fun i => ?_⟩
  by_cases hij : i = j
  · simp only [hij,ite_true,pderiv_X_self,map_one]
  simp only [ite_eq_right hij,pderiv_X_of_ne (Ne.symm hij),map_zero]

variable [Fintype ι]

theorem modulo (hx : HasRow F M x u) (a : ι → QuotientRing ι F M)
    (he : ∀ i, v i = u i + ∑ k, a k * read F M (pderiv i (F k))) :
    HasRow F M x v := by
  have h := hx.add (sum Finset.univ (fun k => relation (a k) k))
  rw [Finset.sum_const_zero,add_zero,← funext he] at h
  exact h

theorem evaluate (hx : HasRow F M x u) (hz : ∀ i, constantCoeff (F i) = 0)
    (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n) (hn : n ≤ M) :
    euler n (ψ x).val = ∑ i, (ψ (u i)).val * euler n (position ψ i) := by
  obtain ⟨p,rfl,hp⟩ := hx
  simpa only [hp] using chain ψ hz hn p

end HasRow
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Cotangent
end
