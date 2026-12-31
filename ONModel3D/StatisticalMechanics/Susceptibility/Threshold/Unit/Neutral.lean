module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit.Rotation
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Primary.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Neutral.Span
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Sum

/-! Pass invariance and centering to an individual conformal law.
The spin decomposition only uses the radial system of this one law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit

open QuantumFieldTheory.SpinField MeasureTheory Filter
open Critical Critical.Interaction Planar.Scaling
open NonGaussian (betaChi)
open Thermal.Bond (Observable)
open Thermal.Dose.Leg (Geometry)
open Thermal.Dose.Neutral.Dipole (vacuum)
open Planar.Stress.Shear.Net.Window (Atom radial_eq interior_of_valid)
open Equator.Law (dimension)
open Equator.Rigid (normalizedKernel)
open Equator.Rigid.Special (primaryLaws)
open Uniqueness.Rank.Radial
open Wall.Read (observation gain specimen space constant vectorize vectorize_constant)
open Wall.Read.Word.Variable (response response_eq)
open scoped InnerProductSpace Topology

variable {ν : Thermal.Bond.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {u : ℕ → ℕ} {X : ℕ → Observable} {p : Ultrafilter ℕ}
    {s : Spacing} {x : space Q (dimension f Q)}

theorem neutral (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ primaryLaws ν S f)
    (g : Geometry (normalizedKernel Q) (dimension f Q)) (hu : ∀ i, 0 < u i)
    (hs : ∀ᶠ i in p, Scalar (X i))
    (hc : ∀ᶠ i in p, ∫ σ, X i σ ∂ν.toMeasure = 0)
    (hread : ∀ A : Wall.Read.Test,
      Tendsto (fun i => Wall.Read.Word.Variable.measure ν hS f Q (dimension f Q)
        s (hu i) (X i) A) (p : Filter ℕ) (𝓝 ⟪x,vectorize Q (dimension f Q) A⟫_ℝ)) :
    x ∈ Thermal.Dose.Leg.Insert.neutral (normalizedKernel Q) (dimension f Q) ∧
      ⟪x,vacuum (normalizedKernel Q) (dimension f Q)⟫_ℝ = 0 := by
  constructor
  · obtain ⟨hP,ht,hl,hh,hcf,hK,_⟩ := Primary.row hν hS hf hQ
    have hspin := @Thermal.Infrared.Moving.Symmetry.neutral_of_spin S
      (Thermal.Bond.Stationary.spinLaw Q) (dimension f Q)
    have hspin' := fun z => hspin (x := z) hS hP ht hl hh.le hcf
    rw [hK] at hspin'
    refine hspin' x (Wall.Read.Symmetry.point g.conformal x ?_)
    intro m w hw
    let a (j : Spin.Color m) : Atom := ⟨⟨m,j,w⟩,interior_of_valid hw⟩
    let z k (i : Spin.Color m) := response ν (u k) (X k)
      (observation ν hS f Q (dimension f Q) s (a i) (hu k))
    have hz (i) : Tendsto (fun k => z k i) (p : Filter ℕ)
        (𝓝 ⟪x,Planar.Stress.Multiple.Expansion.Window.window
          (Planar.Stress.magneticExtension (normalizedKernel Q)) (dimension f Q) i w⟫_ℝ) := by
      have he := hread (Finsupp.single (a i) 1)
      rw [vectorize,Finsupp.linearCombination_single,one_smul,
        radial_eq g.conformal (show (a i).val.valid from hw)] at he
      simpa only [Wall.Read.Word.Variable.measure,Finsupp.linearCombination_single,one_smul]
        using he
    intro U i
    refine tendsto_nhds_unique_of_eventuallyEq (hz i)
      (tendsto_finsetSum Finset.univ fun j _ => (hz j).const_mul (Spin.coefficient U i j)) ?_
    filter_upwards [hs] with k hX
    exact hX.invariant hν hS f Q _ s (hu k) w hw U i
  · rw [← vectorize_constant g]
    refine tendsto_nhds_unique (hread constant) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hc] with i hi
    have he (σ) : observation ν hS f Q (dimension f Q) s Wall.Read.empty (hu i) σ = 1 := by
      let a := reciprocal (u i) (hu i)
      let ω := (probeUnit ν S f a).val • S a σ
      let R := specimen Q (dimension f Q) s Wall.Read.empty
      exact Fintype.prod_empty (fun i : Fin 0 => gain Q *
        ω (componentTest (N := 2) (R.color i) (R.test i)))
    rw [Wall.Read.Word.Variable.measure,constant,Finsupp.linearCombination_single,one_smul,response_eq]
    simp only [he,mul_one,hi,mul_zero]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit
end
