module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Read.Limit
import all ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick.Density

/-! Read the real component moments on separated tensor tests,
then shrink independent probability bumps to distinct points. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation
open Critical.Rotation (productTest productTest_apply moment_product)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open scoped Topology

variable {μ : FieldLaw 2} {M : MomentFamily 2} {K : Kernel 2}

theorem reading (hm : RepresentsMoments μ M) (hk : RepresentsSeparated M K)
    {n : ℕ} (l : Fin n → Fin 2) (f : Fin n → RealTest)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hd : Separate f) :
    RealWord μ l f = integrate (K n l) f := by
  obtain ⟨_,hc,hs⟩ := NonGaussian.Wick.separated_tensor f hf hd (productTest f) (productTest_apply f)
  have he := ((hk n l).2 (productTest f) hc (Set.disjoint_left.mpr fun _ hy h => hs hy h)).2
  apply Complex.ofReal_injective
  refine (moment_product hm l f).symm.trans ?_
  simpa only [integrate,productTest_apply,← Complex.ofReal_mul,integral_complex_ofReal] using he

theorem word_limit (hm : RepresentsMoments μ M) (hk : RepresentsSeparated M K)
    {n : ℕ} (l : Fin n → Fin 2) {x : Config 2 n} (hx : Function.Injective x)
    {F : ℕ → Fin n → RealTest} {a : ℕ → ℝ} (hr : Tendsto a atTop (𝓝 0))
    (hb : ∀ j i, IsUnitBumpAt (F j i) (x i) (a j)) :
    Tendsto (fun j => RealWord μ l (F j)) atTop (𝓝 (K n l x)) := by
  refine (integrate_limit (hk n l).1.continuousOn hx hr hb).congr' ?_
  filter_upwards [eventually_separate hx hr hb] with j hj
  exact (reading hm hk l _ (fun i => (hb j i).hasCompactSupport) hj).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball
