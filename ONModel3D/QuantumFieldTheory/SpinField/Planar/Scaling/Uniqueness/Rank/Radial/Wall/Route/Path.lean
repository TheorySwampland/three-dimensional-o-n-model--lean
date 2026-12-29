module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Route.Path.Iterate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The same finite collection of real bonds and the same constant serve
all dipoles on a prescribed support and every exterior test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Route

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Thermal Thermal.Heat Thermal.Bond.Single.Germ
open NonGaussian (betaChi)
open Real MeasureTheory
open scoped InnerProductSpace

variable {ν : Bond.State} {d D c C δ : ℝ} {p q : Site}


theorem comparison {ν : Bond.State} (hν : IsFreeBoundaryState betaChi ν)
    (h : ∀ d : ℝ, 0 < d → d < 1 → ∃ C : ℝ, 0 < C ∧ Step ν d C)
    (I : Finset Site) {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1) : Comparison ν I δ := by
  choose E D hD hE using fun p q => walk hν h p q δ hd hd'
  let P := I ×ˢ I
  let A := P.biUnion fun z => E z.1 z.2
  let C := ∑ z ∈ P, D z.1 z.2
  have hC : 0 ≤ C := Finset.sum_nonneg fun z _ => (hD z.1 z.2).le
  refine ⟨A,1+C,by positivity,fun p hp q hq x y => ?_⟩
  have hm : (p,q) ∈ P := Finset.mem_product.mpr ⟨hp,hq⟩
  have hD' : D p q ≤ 1+C :=
    (Finset.single_le_sum (f := fun z : Site × Site => D z.1 z.2)
      (fun z _ => (hD z.1 z.2).le) hm).trans (le_add_of_nonneg_left zero_le_one)
  obtain ⟨e,he,hh⟩ := hE p q x y
  have he' : e ∈ A := Finset.mem_biUnion.mpr ⟨(p,q),hm,he⟩
  have hn (e : LatticeBond) : 0 ≤ mixedCov ν (bondValue 2 e) (link x y)^(1-δ) :=
    rpow_nonneg (edge_nonneg hν _ _ _) _
  exact hh.trans (mul_le_mul hD' (Finset.single_le_sum (fun i _ => hn i) he')
    (hn e) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Route
end
