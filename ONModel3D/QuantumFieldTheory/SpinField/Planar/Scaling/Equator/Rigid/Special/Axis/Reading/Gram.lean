module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Reading.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Heat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Boundary

/-! A single joint reconstruction supplies the exact Gram matrix
for all compact real one-leg windows, before any scaling hypothesis. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Reading

open Critical Critical.Interaction Collision MeasureTheory NonGaussian Filter
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open Critical.Rotation (EnergyPoint productTest)
open NonGaussian.Harmonic.Spectrum (Law)
open Boost (Event)
open Projection (leg)
open scoped ContDiff InnerProductSpace ComplexConjugate

variable {Q : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {σ : Measure EnergyPoint} {f g : Event → ℝ}
    (hb : IsJointWickPair M W) (hk : RepresentsSeparated M (Magnetic.kernel Q))
    (hd : ∀ x y : Point 2, x ≠ y → Magnetic.kernel Q 2 ![0,0] ![x,y] = spatial Q (y - x))
    (h : Law (spatial Q) σ)

include hb hk hd h

theorem read_mem (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : MemLp (read f) 2 σ :=
  Margin.memLp_of_heat_diagonal h (read_continuous hf.continuous hc)
    (read_bound (hf.continuous.integrable_of_hasCompactSupport hc))
    (limit hb hk hd h hf hc hf hc)

theorem value (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    W 2 ![0,0] (productTest ![test hf hfc,test hg hgc]) = ∫ z, conj (read f z) * read g z ∂σ :=
  tendsto_nhds_unique (limit hb hk hd h hf hfc hg hgc)
    (Margin.heat_pair_tendsto h (read_mem hb hk hd h hf hfc) (read_mem hb hk hd h hg hgc))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : JointField 2 E (Fin 2)}

theorem gram (hw : J.Represents W) (hr : J.IsRegular) (ha : J.adjoint 0 = 0)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    {u v : Lp ℂ 2 σ} (hu : ⇑u =ᵐ[σ] read f) (hv : ⇑v =ᵐ[σ] read g) :
    ⟪leg J 0 (test hf hfc),leg J 0 (test hg hgc)⟫_ℂ = ⟪u,v⟫_ℂ := by
  rw [Boundary.leg_pair hw hr ha,value hb hk hd h hf hfc hg hgc,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu,hv] with z hu' hv'
  rw [hu',hv',RCLike.inner_apply,mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Reading
