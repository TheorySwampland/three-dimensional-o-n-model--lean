module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Boundary.Analytic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Boundary.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Word
import Mathlib.Tactic.Ring

/-! Recover the ordered real-time two-point kernel from the separated
Euclidean pair. No simultaneous scaling or conformal transformation law
for higher moments is used. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open Critical Critical.Interaction QFTInfra.Foundation QFTInfra.WightmanAxiom
open Filter MeasureTheory Projection Projection.Inversion Boundary
open Critical.Rotation (productTest productTest_apply)
open scoped InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)}
    {M : MomentFamily 2} {K : Kernel 2} {Δ c : ℝ}

theorem Boundary.leg_pair (hw : J.Represents W) (hr : J.IsRegular) (had : J.adjoint 0 = 0)
    (f g : RealTest) :
    ⟪leg J 0 f, leg J 0 g⟫_ℂ = W 2 ![0, 0] (productTest ![f, g]) := by
  have hc : JointField.conjugate (JointField.complexify f) = JointField.complexify f := by
    ext x
    exact Complex.conj_ofReal (f x)
  have h := hr.adjoint 0 (JointField.complexify f) J.vacuum (field J 0 g J.vacuum)
  rw [had, hc] at h
  rw [vacuum_product hw, product_cons, product_cons]
  exact h

theorem Boundary.value (hb : IsJointWickPair M W) (hk : RepresentsSeparated M K)
    (hp : ∀ x y : Point 2, x ≠ y → K 2 ![0, 0] ![x, y] = c * Collision.powerKernel Δ x y)
    (hΔ : 0 ≤ Δ) (hd : Δ < 1) {f g : RealTest}
    (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g) :
    W 2 ![0, 0] (productTest ![f, g]) = ∫ p, ordered Δ c f g p := by
  obtain ⟨F, hF, _, hb', hW⟩ := hb 2 ![0, 0]
  have hs := ConformalFieldTheory.Ward.ordered_slice hk hF (fun u => (hW u).2)
  apply tendsto_nhds_unique_of_eventuallyEq
    (hb' (productTest ![f, g]) direction direction_forward) (test_limit hΔ hd c hf hg)
  filter_upwards [self_mem_nhdsWithin] with ε he
  have hv := (volume_preserving_finTwoArrow (Point 2)).integral_comp' (probe Δ c f g ε)
  change (∫ X : Config 2 2, probe Δ c f g ε (X 0, X 1)) = ∫ p, probe Δ c f g ε p at hv
  refine Eq.trans ?_ hv
  apply integral_congr_ae
  filter_upwards with X
  rw [formula hF hs hp X he, productTest_apply, Fin.prod_univ_two, Complex.ofReal_mul]
  change kernel Δ c ε (X 0) (X 1) * ((f (X 0) : ℂ) * (g (X 1) : ℂ)) =
    (f (X 0) : ℂ) * ((g (X 1) : ℂ) * kernel Δ c ε (X 0) (X 1))
  ring

/-- Wick rotation of the pair with the real field in each slot. -/
theorem twoPoint (hw : J.Represents W) (hr : J.IsRegular) (had : J.adjoint 0 = 0)
    (hb : IsJointWickPair M W) (hk : RepresentsSeparated M K)
    (hp : ∀ x y : Point 2, x ≠ y → K 2 ![0, 0] ![x, y] = c * Collision.powerKernel Δ x y)
    (hΔ : 0 ≤ Δ) (hd : Δ < 1) : TwoPoint J Δ c := by
  intro f g hf hg
  exact ⟨test_integrable hΔ hd c hf hg, (leg_pair hw hr had f g).trans (value hb hk hp hΔ hd hf hg)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
