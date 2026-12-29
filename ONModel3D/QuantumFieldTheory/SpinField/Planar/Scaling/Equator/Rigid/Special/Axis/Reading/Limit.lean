module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Reading.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Reading.Slice
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-! Integrate the analytic two-point identity in the original
spacetime measure and take its Wightman boundary value. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Reading

open Critical Critical.Interaction Collision MeasureTheory NonGaussian Filter
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open Critical.Rotation (EnergyPoint productTest productTest_apply)
open NonGaussian.Harmonic.Spectrum (Law)
open Boost (Event)
open Rigid.Boundary (direction direction_forward)
open scoped Topology ContDiff ComplexConjugate

variable {Q : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {σ : Measure EnergyPoint} {f g : Event → ℝ}

theorem limit (hb : IsJointWickPair M W) (hk : RepresentsSeparated M (Magnetic.kernel Q))
    (hd : ∀ x y : Point 2, x ≠ y → Magnetic.kernel Q 2 ![0,0] ![x,y] = spatial Q (y - x))
    (h : Law (spatial Q) σ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    Tendsto (fun ε => ∫ z, (heat ε z : ℂ) * (conj (read f z) * read g z) ∂σ)
      (𝓝[>] 0) (𝓝 (W 2 ![0,0] (productTest ![test hf hfc,test hg hgc]))) := by
  obtain ⟨F,hF,_,hv,hW⟩ := hb 2 ![0,0]
  have hs := ConformalFieldTheory.Ward.ordered_slice hk hF (fun u => (hW u).2)
  refine (hv (productTest ![test hf hfc,test hg hgc]) direction direction_forward).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  let L := fun p => ∫ z, pair ε f g p z ∂σ
  have hu := (event_preserving.prod event_preserving).integral_comp
    (event.toHomeomorph.prodCongr event.toHomeomorph).toMeasurableEquiv.measurableEmbedding L
  have hi := (volume_preserving_finTwoArrow (Point 2)).integral_comp'
    (fun p => L (event p.1,event p.2))
  change (∫ X : Config 2 2, L (event (X 0),event (X 1))) =
    ∫ p : Point 2 × Point 2, L (event p.1,event p.2) at hi
  rw [← regularized h he hf.continuous hfc hg.continuous hgc]
  refine Eq.trans ?_ (hi.trans hu)
  apply integral_congr_ae
  filter_upwards with X
  rw [formula hF hs hd h X he,productTest_apply,Fin.prod_univ_two,Complex.ofReal_mul]
  change delay σ _ _ * ((f (event (X 0)) : ℂ) * (g (event (X 1)) : ℂ)) = _
  rw [delay,← integral_mul_const]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have hh := signal_realTime ε (event (X 0)) (event (X 1)) z
  rw [show (event (X 1)).1 = X 1 0 from rfl,show (event (X 0)).1 = X 0 0 from rfl] at hh
  simp only [hh,pair,source,map_mul,Complex.conj_ofReal]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Reading
