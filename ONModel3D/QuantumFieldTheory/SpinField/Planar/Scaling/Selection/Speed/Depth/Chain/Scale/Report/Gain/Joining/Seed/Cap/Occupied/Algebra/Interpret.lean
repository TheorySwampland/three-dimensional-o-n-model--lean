module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Word.Read
public import Mathlib.Algebra.MvPolynomial.Eval

/-! Keep a real polynomial witness for every value used by the
complex pressure board. The algebra of actual graphs needs only
real scalars. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied

open Finset MvPolynomial
open scoped Classical

variable {σ R I : Type} [CommRing R] [Algebra ℝ R]

def Interpret (z : σ → R) (x : MvPolynomial σ ℂ) (v : R) :=
  ∃ p : MvPolynomial σ ℝ, MvPolynomial.map Complex.ofRealHom p = x ∧ aeval z p = v

namespace Interpret

variable {z : σ → R} {x y : MvPolynomial σ ℂ} {u v : R}

theorem zero (z : σ → R) : Interpret z 0 0 :=
  ⟨0,map_zero _,map_zero _⟩

theorem one (z : σ → R) : Interpret z 1 1 :=
  ⟨1,map_one _,map_one _⟩

theorem letter (z : σ → R) (i : σ) : Interpret z (X i) (z i) :=
  ⟨X i,map_X ..,aeval_X ..⟩

theorem scalar (z : σ → R) (r : ℝ) :
    Interpret z (algebraMap ℂ _ (r:ℂ)) (algebraMap ℝ R r) :=
  ⟨C r,map_C ..,aeval_C ..⟩

theorem add (h : Interpret z x u) (k : Interpret z y v) : Interpret z (x+y) (u+v) := by
  obtain ⟨p,rfl,rfl⟩ := h
  obtain ⟨q,rfl,rfl⟩ := k
  exact ⟨p+q,map_add ..,map_add ..⟩

theorem sub (h : Interpret z x u) (k : Interpret z y v) : Interpret z (x-y) (u-v) := by
  obtain ⟨p,rfl,rfl⟩ := h
  obtain ⟨q,rfl,rfl⟩ := k
  exact ⟨p-q,map_sub ..,map_sub ..⟩

theorem mul (h : Interpret z x u) (k : Interpret z y v) : Interpret z (x*y) (u*v) := by
  obtain ⟨p,rfl,rfl⟩ := h
  obtain ⟨q,rfl,rfl⟩ := k
  exact ⟨p*q,map_mul ..,map_mul ..⟩

theorem sum {s : Finset I} {f : I → MvPolynomial σ ℂ} {g : I → R}
    (h : ∀ i ∈ s, Interpret z (f i) (g i)) :
    Interpret z (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]; exact zero _
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h _ (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem prod {s : Finset I} {f : I → MvPolynomial σ ℂ} {g : I → R}
    (h : ∀ i ∈ s, Interpret z (f i) (g i)) :
    Interpret z (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,prod_empty]; exact one _
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact (h _ (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

omit [Algebra ℝ R] in
private theorem expanded (z : σ → R) (d : σ →₀ ℕ) :
    (d.toMultiset.map z).prod = d.prod (fun i k => z i ^ k) := by
  rw [Finsupp.toMultiset_map,Finsupp.prod_toMultiset,
    Finsupp.prod_mapDomain_index pow_zero pow_add]

theorem measured (h : Interpret z x u)
    (L : MvPolynomial σ ℂ →ₗ[ℂ] ℂ) (φ : R →ₗ[ℝ] ℝ)
    (he : ∀ d : σ →₀ ℕ, L (monomial d 1) = (φ (d.toMultiset.map z).prod : ℂ)) :
    L x = (φ u : ℂ) := by
  obtain ⟨p,rfl,rfl⟩ := h
  induction p using MvPolynomial.induction_on' with
  | add _ _ ha hb => rw [map_add,map_add,ha,hb,map_add,map_add,Complex.ofReal_add]
  | monomial d r =>
    have hm : monomial d (Complex.ofRealHom r) =
        (r:ℂ) • (monomial d 1 : MvPolynomial σ ℂ) := by rw [smul_monomial,smul_eq_mul,mul_one]; rfl
    rw [map_monomial,hm,map_smul,he,expanded,aeval_monomial,← Algebra.smul_def,
      map_smul,smul_eq_mul,smul_eq_mul,Complex.ofReal_mul]

end Interpret

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied
end
