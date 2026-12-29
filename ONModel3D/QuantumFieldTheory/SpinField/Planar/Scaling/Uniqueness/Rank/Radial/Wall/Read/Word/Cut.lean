module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Fourier.Cut
import Mathlib.Tactic.Ring

/-! Splitting off two opposite letters preserves separation of all test
windows. Flipping both signs conjugates exactly the two-letter factor. -/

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

open Thermal.Dose.Neutral.Fourier (Cut)

variable {k : ℕ} {a : Label (k+1)} (c : Cut a)
    {g : Fin (2*(k+1)+2) → RealTest}

def rest (c : Cut a) (g : Fin (2*(k+1)+2) → RealTest) := g ∘ c.skip

def pair (c : Cut a) (g : Fin (2*(k+1)+2) → RealTest) : Fin 2 → RealTest :=
  ![g c.left,g (c.left.succAbove c.right)]

private theorem restricted {m n : ℕ} {v : Fin m → RealTest} (hv : Valid v)
    {p : Fin n → Fin m} (hp : Function.Injective p) :
    Valid (v ∘ p) :=
  ⟨fun i => hv.compact (p i),fun i => hv.inside (p i),
    fun _ _ h => hv.disjoint (hp.ne h)⟩

private def chosen : Fin 2 → Fin (2*(k+1)+2) :=
  ![c.left,c.left.succAbove c.right]

private theorem chosen_injective : Function.Injective (chosen c) :=
  Matrix.injective_pair_iff_ne.mpr (Fin.succAbove_ne _ _).symm

private theorem pair_eq (g : Fin (2*(k+1)+2) → RealTest) :
    pair c g = g ∘ chosen c := by
  funext i
  fin_cases i <;> rfl

theorem rest_valid (hg : Valid g) : Valid (rest c g) :=
  restricted hg (Fin.succAbove_right_injective.comp Fin.succAbove_right_injective)

theorem pair_valid (hg : Valid g) : Valid (pair c g) := by
  rw [pair_eq]
  exact restricted hg (chosen_injective c)

theorem append_valid (hg : Valid g) : Valid (Fin.append (rest c g) (pair c g)) := by
  have hi : Function.Injective (Fin.append c.skip (chosen c)) := by
    refine Fin.append_injective_iff.mpr
      ⟨Fin.succAbove_right_injective.comp Fin.succAbove_right_injective,chosen_injective c,?_⟩
    intro i j
    fin_cases j
    · exact Fin.succAbove_ne _ _
    exact (Fin.succAbove_right_injective.ne (Fin.succAbove_ne _ _))
  have he : Fin.append (rest c g) (pair c g) = g ∘ Fin.append c.skip (chosen c) := by
    funext i
    rw [pair_eq]
    cases i using Fin.addCases <;> simp only [Function.comp_apply,Fin.append_left,
      Fin.append_right,rest]
  rw [he]
  exact restricted hg hi

private theorem full_read (ω : Field 2) (g : Fin (2*(k+1)+2) → RealTest) :
    charge a.q g ω =
      ((magnetic ω (g c.left) * conj (magnetic ω (g (c.left.succAbove c.right)))) *
        ∏ i, if c.rest.q i then magnetic ω (rest c g i) else conj (magnetic ω (rest c g i))).re := by
  erw [charge,Fin.prod_univ_succAbove _ c.left,Fin.prod_univ_succAbove _ c.right,
    c.plus,c.minus,← mul_assoc]
  rfl

private theorem other_read (ω : Field 2) (g : Fin (2*(k+1)+2) → RealTest) :
    charge c.other.q g ω =
      (conj (magnetic ω (g c.left) * conj (magnetic ω (g (c.left.succAbove c.right)))) *
        ∏ i, if c.rest.q i then magnetic ω (rest c g i) else conj (magnetic ω (rest c g i))).re := by
  erw [charge,Fin.prod_univ_succAbove _ c.left,Fin.prod_univ_succAbove _ c.right,← mul_assoc]
  simp only [Cut.other,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,map_mul,
    starRingEnd_self_apply]
  rfl

private theorem pair_read (ω : Field 2) (g : Fin (2*(k+1)+2) → RealTest) :
    charge c.pair.q (pair c g) ω =
      (magnetic ω (g c.left) * conj (magnetic ω (g (c.left.succAbove c.right)))).re := by
  rw [charge,Fin.prod_univ_two]
  rfl

private theorem average (z w : ℂ) :
    w.re * z.re = (1/2:ℝ) * ((z*w).re + (conj z * w).re) := by
  rw [Complex.mul_re,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem charge_cut (g : Fin (2*(k+1)+2) → RealTest) (ω : Field 2) :
    charge c.rest.q (rest c g) ω * charge c.pair.q (pair c g) ω =
      (1/2:ℝ) * (charge a.q g ω + charge c.other.q g ω) := by
  rw [full_read c,other_read c,pair_read c,charge]
  exact average _ _

theorem sample_cut (ν : Thermal.Bond.State) {S : LatticeFamily} (hS : IsRawField S)
    (f : RealTest) (Q : FieldLaw 2) (Δ : ℝ) (s : Spacing) {n : ℕ} (hn : 0 < n)
    (c : Cut a) (hg : Valid g) :
    let R := sample ν hS f Q Δ s hn
    R (item c.rest.q (rest_valid c hg)) * R (item c.pair.q (pair_valid c hg)) =
      (1/2:ℝ) • (R (item a.q hg) + R (item c.other.q hg)) := by
  apply ContinuousMap.ext
  intro σ
  simp only [ContinuousMap.mul_apply,ContinuousMap.smul_apply,ContinuousMap.add_apply,
    smul_eq_mul,sample_item]
  have he : image Δ s (pair c g) = pair c (image Δ s g) := by
    rw [pair_eq,pair_eq]
    rfl
  rw [he]
  exact charge_cut c (image Δ s g) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
end
