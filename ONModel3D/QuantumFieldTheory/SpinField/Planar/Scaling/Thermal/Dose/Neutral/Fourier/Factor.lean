module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Fourier.Cut

/-! Identify the actual two-leg insertion on a neutral word
by expanding its two real charge polynomials in the original
ordering of the sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Fourier

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open Stress.Insertion.Radial
open Stress.Geometry
open Leg (Magnetic Geometry)
open Uniqueness.Rank.Radial hiding step
open Crossing (Spectrum)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ d : ℝ} {m k : ℕ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q : FieldLaw 2} {μ : Spectrum}

open scoped ComplexConjugate

namespace Cut

variable {a : Label (k+1)} (c : Cut a)

def trace (i : Spin.Color (2*(k+1)+2)) : Spin.Color 2 :=
  ![i c.left,i (c.left.succAbove c.right)]

theorem split_product (q : Fin (2*(k+1)+2) → Bool) (i : Spin.Color (2*(k+1)+2)) :
    product q i =
      (leg (q c.left) (i c.left) * leg (q (c.left.succAbove c.right))
        (i (c.left.succAbove c.right))) * product (q ∘ c.skip) (i ∘ c.skip) := by
  rw [product,Fin.prod_univ_succAbove _ c.left,Fin.prod_univ_succAbove _ c.right,mul_assoc]
  rfl

theorem factor (i : Spin.Color (2*(k+1)+2)) :
    (product c.pair.q (c.trace i)).re * (product c.rest.q (i ∘ c.skip)).re =
      ((product a.q i).re + (product c.other.q i).re) / 2 := by
  have he : product c.pair.q (c.trace i) =
      leg true (i c.left) * leg false (i (c.left.succAbove c.right)) := by
    change product (m := 2) _ _ = _
    rw [product,Fin.prod_univ_two]
    rfl
  have ha : product a.q i = product c.pair.q (c.trace i) * product c.rest.q (i ∘ c.skip) := by
    erw [c.split_product a.q i,c.plus,c.minus,he]
    rfl
  have hb : product c.other.q i =
      conj (product c.pair.q (c.trace i)) * product c.rest.q (i ∘ c.skip) := by
    have hs : c.other.q ∘ c.skip = c.rest.q := by
      funext j
      simp [skip,other]
    have hl (b : Bool) (j : Fin 2) : conj (leg b j) = leg (!b) j := by
      cases b <;> fin_cases j <;> simp [leg]
    erw [c.split_product c.other.q i,hs,he,map_mul,hl,hl]
    simp only [other,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
    rfl
  rw [ha,hb,Complex.mul_re,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

def mixed (K : Kernel 2) (Δ : ℝ) : Magnetic K Δ :=
  ∑ i : Spin.Color (2*(k+1)+2), ((product c.pair.q (c.trace i)).re *
    (product c.rest.q (i ∘ c.skip)).re) • state (magneticExtension K) Δ i a.p

theorem mixed_eq :
    c.mixed K Δ = (1/2:ℝ) • (a.read K Δ + c.other.read K Δ) := by
  simp only [mixed,Label.read,cosine,← Finset.sum_add_distrib,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = (1/2:ℝ) • ((product a.q i).re • state (magneticExtension K) Δ i a.p +
    (product c.other.q i).re • state (magneticExtension K) Δ i a.p)
  rw [c.factor,← add_smul,smul_smul]
  ring_nf

end Cut

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Fourier
end
