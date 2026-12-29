module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Reading.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing.Dense
import UniqueCFT.Field.Spectrum.Gram

/-! Real-time test vectors in the given joint field realize the full
joint spectrum by a complex linear isometry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Reading

open Critical Critical.Interaction MeasureTheory NonGaussian Set
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open Critical.Rotation (EnergyPoint)
open NonGaussian.Harmonic.Spectrum (Law)
open Boost (Event)
open Projection (leg)
open UniqueCFT.GNS.Spectrum.Wick (Total SameGram)
open scoped ContDiff

variable {Q : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {σ : Measure EnergyPoint} {τ : Measure ℝ} {q C : ℝ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {J : JointField 2 E (Fin 2)}

def Realizes (J : JointField 2 E (Fin 2)) (V : Lp ℂ 2 σ →ₗᵢ[ℂ] E) : Prop :=
  ∀ (f : Event → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (u : Lp ℂ 2 σ), ⇑u =ᵐ[σ] read f → V u = leg J 0 (test hf hc)

theorem realize (hb : IsJointWickPair M W) (hk : RepresentsSeparated M (Magnetic.kernel Q))
    (hd : ∀ x y : Point 2, x ≠ y → Magnetic.kernel Q 2 ![0,0] ![x,y] = spatial Q (y - x))
    (h : Law (spatial Q) σ) (hw : J.Represents W) (hr : J.IsRegular) (ha : J.adjoint 0 = 0)
    (hm : σ.map Prod.fst = τ) (hq : 0 < q) (hcap : τ ≤ ENNReal.ofReal C • Spectral.weight q) :
    ∃ V : Lp ℂ 2 σ →ₗᵢ[ℂ] E, Realizes J V := by
  have := h.locallyFinite
  let D := {f : Event → ℝ // ContDiff ℝ ∞ f ∧ HasCompactSupport f}
  let X (f : D) := (read_mem hb hk hd h f.property.1 f.property.2).toLp _
  let Y (f : D) := leg J 0 (test f.property.1 f.property.2)
  have hx (f : D) : ⇑(X f) =ᵐ[σ] read f.val :=
    (read_mem hb hk hd h f.property.1 f.property.2).coeFn_toLp
  have ht : Total X := by
    apply (Crossing.dense (h.cone.mono fun _ hz => hz 0) hm hq hcap).mono
    apply Submodule.span_mono
    rintro u ⟨f,hf,hc,_,hu⟩
    exact ⟨⟨f,hf,hc⟩,Lp.ext ((hx _).trans hu.symm)⟩
  have hg : SameGram X Y := fun f g => gram hb hk hd h hw hr ha
    f.property.1 f.property.2 g.property.1 g.property.2 (hx f) (hx g)
  refine ⟨hg.isometry ht,?_⟩
  intro f hf hc u hu
  let i : D := ⟨f,hf,hc⟩
  rw [show u = X i from Lp.ext (hu.trans (hx i).symm)]
  exact hg.isometry_apply ht i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Reading
end
