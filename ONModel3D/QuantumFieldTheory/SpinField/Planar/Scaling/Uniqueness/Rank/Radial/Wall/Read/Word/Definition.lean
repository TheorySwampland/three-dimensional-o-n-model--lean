module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Origin

/-! A sign list determines one finite linear combination of the magnetic
window atoms. Its reflected sample is exactly the real part of the
corresponding product of the charged magnetic observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word

open Critical Critical.Interaction MeasureTheory Filter
open NonGaussian (betaChi)
open QFTInfra.Foundation QFTInfra.CFT
open Thermal.Bond.Single
open Stress (magneticExtension)
open Stress.Multiple.Expansion.Window
open Stress.Shear.Net.Window (Atom radial radial_eq interior_of_valid)
open Equator.Rigid (normalizedKernel)
open Equator.Law (dimension)
open Thermal.Dose.Neutral.Fourier (Label cosine product leg)
open Thermal.Dose.Leg (Geometry)
open scoped Topology InnerProductSpace ComplexConjugate

variable {ν : Thermal.Bond.State} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ} {Δ : ℝ}
    {m k : ℕ} {g : Fin m → RealTest} {s : Spacing}

def entry (l : Spin.Color m) (hg : Valid g) : Atom := ⟨⟨m,l,g⟩,interior_of_valid hg⟩

def item (q : Fin m → Bool) (hg : Valid g) : Test :=
  ∑ l : Spin.Color m, (product q l).re • Finsupp.single (entry l hg) 1

def image (Δ : ℝ) (s : Spacing) (g : Fin m → RealTest) : Fin m → RealTest :=
  fun i => placeTest Δ s 0 (placeTest Δ quarter 0 (kelvin Δ (g i)))

def charge (q : Fin m → Bool) (g : Fin m → RealTest) (ω : Field 2) : ℝ :=
  (∏ i, if q i then magnetic ω (g i) else conj (magnetic ω (g i))).re

theorem vectorize_item (hc : (magneticExtension (normalizedKernel Q)).IsConformal (fun _ => Δ))
    (q : Fin m → Bool) (hg : Valid g) :
    vectorize Q Δ (item q hg) = ∑ l, (product q l).re •
      window (magneticExtension (normalizedKernel Q)) Δ l g := by
  rw [item,map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul,vectorize,Finsupp.linearCombination_single,one_smul,
    radial_eq hc (show (entry l hg).val.valid from hg)]
  rfl

theorem charge_eq (q : Fin m → Bool) (g : Fin m → RealTest) (ω : Field 2) :
    charge q g ω = ∑ l : Spin.Color m, (product q l).re *
      ∏ i, ω (componentTest (l i) (g i)) := by
  let f := fun i j => leg (q i) j * (ω (componentTest (N := 2) j (g i)) : ℂ)
  have he (i) : (if q i then magnetic ω (g i) else conj (magnetic ω (g i))) =
      ∑ j : Fin 2, f i j := by
    rw [Fin.sum_univ_two]
    cases hh : q i <;> simp [f,hh,leg,magnetic] <;> rfl
  have hh := Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset (Fin 2))) f
  rw [Fintype.piFinset_univ] at hh
  simp only [charge,he,hh,Complex.re_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [f,Finset.prod_mul_distrib,← Complex.ofReal_prod,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,product]

theorem sample_item (ν : Thermal.Bond.State) (hS : IsRawField S) (f : RealTest)
    (Q : FieldLaw 2) (Δ : ℝ) (s : Spacing) {n : ℕ} (hn : 0 < n)
    (q : Fin m → Bool) (hg : Valid g) (σ : SpinConfiguration 2) :
    sample ν hS f Q Δ s hn (item q hg) σ =
      charge q (image Δ s g)
        (gain Q • ((probeUnit ν S f (reciprocal n hn)).val • S (reciprocal n hn) σ)) := by
  simp only [item,map_sum,map_smul,ContinuousMap.sum_apply,ContinuousMap.smul_apply,
    smul_eq_mul,charge_eq]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [sample,Finsupp.linearCombination_single,one_smul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
end
