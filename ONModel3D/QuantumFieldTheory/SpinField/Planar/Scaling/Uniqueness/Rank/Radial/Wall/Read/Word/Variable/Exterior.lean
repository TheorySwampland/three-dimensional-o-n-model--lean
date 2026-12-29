module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Reached

/-! A true corner observable and its inner Gibbs update give the same
exterior pairing with the moving source's fixed reference divisor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable

open Critical Critical.Interaction MeasureTheory Filter StatisticalMechanics
open NonGaussian (betaChi)
open Thermal.Bond (Observable width ball box_subset_ball exterior_pair)
open Thermal.Bond.Single.History.Moment (DX)
open Equator.Law (dimension)
open Thermal.Infrared.Correlation (tick)
open scoped Topology

variable {ν : Thermal.Bond.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {u r : ℕ → ℕ} {X Z : ℕ → Observable} {p : Ultrafilter ℕ}
    {n R : ℕ} {s : Spacing}

def ExteriorAgreement (ν : Thermal.Bond.State) (R : ℕ) (X Z : Observable) : Prop :=
  ∀ Y : Observable, DependsOn Y (box R : Set Site)ᶜ →
    (∫ σ, X σ * Y σ ∂ν.toMeasure) = ∫ σ, Z σ * Y σ ∂ν.toMeasure

theorem ExteriorAgreement.resample (hν : IsFreeBoundaryState betaChi ν)
    {D : Finset Site} (hD : D ⊆ box R) (Z : Observable) :
    ExteriorAgreement ν R ⟨_,continuous_resample betaChi D Z⟩ Z := by
  intro Y hY
  refine (exterior_pair hν D Z Y ?_).symm
  intro σ η
  apply hY
  intro x hx
  exact dite_eq_right (fun h => hx (hD h))

theorem ExteriorAgreement.response {X Z Y : Observable}
    (h : ExteriorAgreement ν R X Z) (hR : 2*(R:ℝ) < width (s.val/8) n) (hY : Far n s Y) :
    response ν n X Y = (DX ν X (width 1 n))⁻¹ *
      ∫ σ, Z σ * Y σ ∂ν.toMeasure := by
  rw [response_eq,h Y]
  exact hY.mono (Set.compl_subset_compl.mpr (Finset.coe_subset.mpr (box_subset_ball hR)))

theorem reading_eq (hS : IsRawField S) (h : Realizes ν S f u Q)
    (ht : Tendsto r (p : Filter ℕ) atTop) (hm : ∀ L : ℕ, ∀ᶠ i in p, L*r i ≤ u i)
    (ha : ∀ᶠ i in p, ExteriorAgreement ν (r i) (X i) (Z i))
    (j : ℕ) (d : ℝ) (A : Read.Test) :
    ∀ᶠ i in p,
      reading ν hS f Q h.pos X d A (j,i) =
        (tick j)^d * ((DX ν (X i) (width 1 (u i)))⁻¹ *
          ∫ σ, Z i σ * Read.sample ν hS f Q (dimension f Q) (clock j) (h.pos i) A σ ∂ν.toMeasure) := by
  have hp : 0 < (clock j).val/8 := div_pos (clock j).property (by norm_num)
  filter_upwards [ha,Dual.Variable.room hm ht hp] with i hi hr
  rw [reading,form,← sample_measure]
  rw [hi.response hr.2 (sample_far ν hS f Q (dimension f Q) (clock j) (h.pos i) A)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable
end
