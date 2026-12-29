module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Finite

/-! Neutral real characters on the original spin space. Products of
their real parts generate no new charges beyond the dipole subgroup. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Infrared (Observable)
open scoped Topology InnerProductSpace

variable {ν : Bond.State} {S : LatticeFamily} {I : Finset Site} {δ : ℝ}

open NonGaussian.Bridge.Arm (readCharge)
open XY (Charge point)
open Heat (mark)

def neutral := Subgroup.closure (Set.range (Function.uncurry sourcePair))

def cosine (p : Charge Site) : Observable :=
  ⟨fun σ => XY.re (p (fun x => point (σ x))), XY.continuous_re.comp ((map_continuous p).comp
    (continuous_pi fun x => point.continuous.comp (continuous_apply x)))⟩

def words := Submodule.span ℝ {F | ∃ θ ∈ neutral, F = cosine θ}

def InteriorWord (X : Observable) : Prop := X ∈ words

theorem letter {θ : Charge Site} (hθ : θ ∈ neutral) : InteriorWord (cosine θ) :=
  Submodule.subset_span ⟨θ,hθ,rfl⟩

theorem link_word (x y : Site) : InteriorWord (link x y) := by
  rw [show link x y = cosine (sourcePair x y) from ContinuousMap.ext (link_charge _ _)]
  exact letter (Subgroup.subset_closure ⟨(x,y),rfl⟩)

theorem cosine_product (p q : Charge Site) :
    cosine p * cosine q = (2:ℝ)⁻¹ • (cosine (p*q) + cosine (p/q)) := by
  ext σ
  let w := fun z => point (σ z)
  change XY.re (p w) * XY.re (q w) = 2⁻¹ * (XY.re (p w * q w) + XY.re (p w / q w))
  rw [XY.real_mul,XY.real_div]
  ring

theorem cosine_cov (ν : Bond.State) (θ : Charge Site) (x y : Site) :
    mixedCov ν (cosine θ) (link x y) = mark (readCharge ν) (sourcePair x y) θ := by
  rw [mixedCov_symm,show link x y = cosine (sourcePair x y) from ContinuousMap.ext (link_charge _ _)]
  rw [mixedCov_sub]
  have he (p q : Charge Site) (σ) :
      cosine p σ * cosine q σ = (2:ℝ)⁻¹ * (cosine (p*q) σ + cosine (p/q) σ) :=
    DFunLike.congr_fun (cosine_product p q) σ
  have hi (p : Charge Site) : Integrable (cosine p) ν.toMeasure :=
    (cosine p).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [he,integral_const_mul,integral_add (hi _) (hi _),mark,div_eq_inv_mul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ
end
