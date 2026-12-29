module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Reading.Cluster
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Sector

/-! The actual compact real vacuum legs give local sectors in a single joint spectral space. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open MeasureTheory Critical QFTInfra.Foundation QFTInfra.WightmanAxiom UniqueCFT.Modular
open Critical.Rotation (EnergyPoint)
open Projection (leg Sector Pulses)
open scoped ContDiff Topology

variable {σ : Measure EnergyPoint} {τ : Measure ℝ} {q C : ℝ}

theorem windowOf_test {f : Turn.Event → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    windowOf (Reading.test hf hc) = f := by
  funext p
  change Reading.test hf hc (Reading.event.symm p) = f p
  rw [Reading.test_apply, Reading.event.apply_symm_apply]

def spectralLeg (σ : Measure EnergyPoint) (F : RealTest) : Lp ℂ 2 σ := by
  classical
  exact if h : MemLp (Reading.read (windowOf F)) 2 σ then h.toLp _ else 0

theorem spectralLeg_apply {F : RealTest} (hF : MemLp (Reading.read (windowOf F)) 2 σ) :
    ⇑(spectralLeg σ F) =ᵐ[σ] Reading.read (windowOf F) := by
  classical
  rw [spectralLeg, dite_eq_left hF]
  exact hF.coeFn_toLp

theorem spectralLeg_dense [SigmaFinite σ]
    (hm : ∀ F : RealTest, HasCompactSupport ⇑F → MemLp (Reading.read (windowOf F)) 2 σ)
    (hσ : ∀ᵐ z ∂σ, |z.2 0| ≤ z.1)
    (hmarg : σ.map Prod.fst = τ) (hq : 0 < q) (hcap : τ ≤ ENNReal.ofReal C • Spectral.weight q) :
    Dense (Submodule.span ℂ (Projection.windows (spectralLeg σ) Set.univ) : Set (Lp ℂ 2 σ)) := by
  apply (Crossing.dense hσ hmarg hq hcap).mono
  apply Submodule.span_mono
  rintro x ⟨f,hf,hc,_,hx⟩
  let F := Reading.test hf hc
  have hF : HasCompactSupport ⇑F := hc.comp_homeomorph Reading.event.toHomeomorph
  refine ⟨F, ⟨hF, Set.subset_univ _⟩, Lp.ext ?_⟩
  have hu := spectralLeg_apply (hm F hF)
  rw [show windowOf F = f from windowOf_test hf hc] at hu
  exact hu.trans hx.symm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : JointField 2 E (Fin 2)} {V : Lp ℂ 2 σ →ₗᵢ[ℂ] E}

theorem spectralLeg_leg (h : Reading.Realizes J V)
    (hm : ∀ F : RealTest, HasCompactSupport ⇑F → MemLp (Reading.read (windowOf F)) 2 σ)
    (F : RealTest) (hc : HasCompactSupport ⇑F) :
    V (spectralLeg σ F) = leg J 0 F :=
  h.leg hc (spectralLeg_apply (hm F hc))

variable [CompleteSpace E] {M : VonNeumannAlgebra E} {W : JointDistribution 2 (Fin 2)}
    {D : Set (Point 2)} {a : Point 2}

theorem spectral_sector [SigmaFinite σ] (h : Reading.Realizes J V)
    (hm : ∀ F : RealTest, HasCompactSupport ⇑F → MemLp (Reading.read (windowOf F)) 2 σ)
    (hσ : ∀ᵐ z ∂σ, |z.2 0| ≤ z.1)
    (hmarg : σ.map Prod.fst = τ) (hq : 0 < q) (hcap : τ ≤ ENNReal.ofReal C • Spectral.weight q)
    (hr : J.IsRegular) (had : ∀ i, J.adjoint i = i) (hw : J.Represents W)
    (hW : IsWightmanMultiplet W) (hD : D ∈ 𝓝 a)
    (hp : Pulses J M D) (hM' : Cyclic M.commutant J.vacuum.val) :
    ∃ S : Sector J D (Lp ℂ 2 σ), S.embed = V ∧ S.vector = spectralLeg σ :=
  fixed_sector V (spectralLeg σ) (spectralLeg_leg h hm)
    (spectralLeg_dense hm hσ hmarg hq hcap) hr had hw hW hD hp hM'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
end
