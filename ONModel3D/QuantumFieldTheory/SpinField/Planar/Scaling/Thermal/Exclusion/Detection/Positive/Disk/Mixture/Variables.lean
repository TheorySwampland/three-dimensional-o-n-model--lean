module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Finite

/-! The full Gibbs conditional weight and its retained marginal
on the common product of exterior, rim and interior spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs.Mixture

open Split (Mask Core Base Outer Rim separate paste)
open CenterPlane (observed observed_le)
open scoped ENNReal

variable (S : Mask h)

abbrev Sample := Base S × Config (Core S)

abbrev baseLaw := (Split.law S).prod (prior (Core S))

def full : C(Sample S,ℝ) :=
  ⟨fun t => normalized h (t.1.1,(separate S).symm (t.1.2,t.2)),
    (normalized h).continuous.comp (continuous_fst.fst.prodMk
      ((separate S).symm.continuous.comp (continuous_fst.snd.prodMk continuous_snd)))⟩

theorem full_pos (t : Sample S) : 0 < full S t := normalized_pos _ _ _

def marginal : C(Base S,ℝ) :=
  ⟨fun p => ∫ x, full S (p,x) ∂prior (Core S),
    continuous_integral (f := fun p x => full S (p,x)) (full S).continuous⟩

theorem marginal_pos (p : Base S) : 0 < marginal S p :=
  strict ((full S).continuous.comp (continuous_const.prodMk continuous_id)) (fun _ => full_pos S _)

def product : C(Sample S,ℝ) :=
  ⟨fun t => marginal S t.1 * root S t.1.2 t.2 ^ 2,
    ((marginal S).continuous.comp continuous_fst).mul
      ((((root S).continuous.comp continuous_fst.snd).eval continuous_snd).pow 2)⟩

theorem product_pos (t : Sample S) : 0 < product S t :=
  mul_pos (marginal_pos _ _) (sq_pos_of_pos (root_pos _ _ _))

def tilted (f : C(Sample S,ℝ)) :=
  (baseLaw S).withDensity (fun p => ENNReal.ofReal (f p))

instance (f : C(Sample S,ℝ)) : IsFiniteMeasure (tilted S f) :=
  isFiniteMeasure_withDensity_ofReal
    (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)).2

theorem tilted_ac (f g : C(Sample S,ℝ)) (hg : ∀ t, 0 < g t) :
    tilted S f ≪ tilted S g :=
  (withDensity_absolutelyContinuous ..).trans (withDensity_absolutelyContinuous'
    g.continuous.measurable.ennreal_ofReal.aemeasurable
    (.of_forall fun t => (ENNReal.ofReal_pos.mpr (hg t)).ne'))

end Gibbs.Mixture

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
