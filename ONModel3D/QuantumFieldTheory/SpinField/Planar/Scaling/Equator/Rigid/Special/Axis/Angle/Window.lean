module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Angle.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Angle.Rapid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.GeneralShift

/-! Every compact real source gives the same time moment on all
diamonds once its support fits inside the smallest one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Angle

open MeasureTheory Filter Critical Collision Margin Vacuum
open Critical.Rotation (EnergyPoint)
open NonGaussian.Harmonic.Spectrum (Law Radial)
open UniqueCFT.Modular.Inclusion (Ground Kinematics StandardAt)
open UniqueCFT.Geometry.Wedge (ofSpaceTime Translation Motion conjugate)
open UniqueCFT.Geometry.Sector (cone wedge)
open UniqueCFT.Geometry.Cone (vertical)
open Transfer (diamond physicalDiamond)
open Projection (Inside)
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {T : Translation E} {σ : Measure EnergyPoint}
    {J : Lp ℂ 2 σ →ₗᵢ[ℂ] E} {a b q C : ℝ} {n : ℕ}
    {τ : Measure ℝ} {P : QFTInfra.Foundation.Point 2 → ℝ}

open Reading (read)

def moment (σ : Measure EnergyPoint) (F : RealTest) :=
  ∫ z, z.1 * ‖read (windowOf F) z‖^2 ∂σ

variable {F : RealTest}

theorem read_integrable (hm : σ.map Prod.fst = τ) (hq : 0 < q)
    (hcap : τ ≤ ENNReal.ofReal C • Spectral.weight q) (hf : HasCompactSupport ⇑F) :
    Integrable (read (windowOf F)) σ := by
  apply (integrable_norm_iff ((Reading.read_continuous (windowOf_smooth F).continuous
    (windowOf_compact hf)).aestronglyMeasurable)).mp
  simpa only [pow_zero,one_mul] using rapid hm hq hcap hf 0

theorem square_integrable (hm : σ.map Prod.fst = τ) (hq : 0 < q)
    (hcap : τ ≤ ENNReal.ofReal C • Spectral.weight q) (hf : HasCompactSupport ⇑F) (k : ℕ) :
    Integrable (fun z => z.1^k * ‖read (windowOf F) z‖^2) σ := by
  obtain ⟨B,hB⟩ := Reading.read_bound ((windowOf_smooth F).continuous.integrable_of_hasCompactSupport
    (windowOf_compact hf))
  have hr := Reading.read_continuous (windowOf_smooth F).continuous (windowOf_compact hf)
  refine ((rapid hm hq hcap hf k).norm.mul_const B).mono'
    (((continuous_fst.pow k).mul (hr.norm.pow 2)).aestronglyMeasurable) ?_
  filter_upwards with z
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (sq_nonneg _),norm_norm,sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB z) (norm_nonneg _))
    (norm_nonneg _)

theorem read_memLp (hm : σ.map Prod.fst = τ) (hq : 0 < q)
    (hcap : τ ≤ ENNReal.ofReal C • Spectral.weight q) (hf : HasCompactSupport ⇑F) :
    MemLp (read (windowOf F)) 2 σ := by
  apply (memLp_two_iff_integrable_sq_norm
    (read_integrable hm hq hcap hf).aestronglyMeasurable).mpr
  simpa only [pow_zero,one_mul] using square_integrable hm hq hcap hf 0

theorem window (K : Kinematics G) (H : Shift G) (hJ : Crossing.InNet G J)
    (ht : T.Covariant G.net.alg) (hΩ : ∀ s, T.op (ofSpaceTime s 0 0) G.vacuum = G.vacuum)
    (hmove : ∀ s x, J (timePhase s x) = T.op (ofSpaceTime s 0 0) (J x))
    (hB : Boost.Transports G J)
    (hs : ∀ t > (0:ℝ), ∀ θ, StandardAt (G.net.alg (wedge t 0 θ)) G.vacuum)
    (h : Law P σ) (hm : σ.map Prod.fst = τ) (hq : 0 < q)
    (hcap : τ ≤ ENNReal.ofReal C • Spectral.weight q)
    (ha : 1 ≤ a) (hf : Inside (diamond a 1) F) :
    let z := T.op (ofSpaceTime a 0 0) (J (spectralLeg σ F))
    Constants (network G) z ∧ Supports (network G) z (a+1) (moment σ F) := by
  have := h.locallyFinite
  have hpos : 0 < a+1 := add_pos (one_pos.trans_le ha) one_pos
  have hx := maps hJ (Transfer.diamond_open a 1) _
    (windows_subset_realWindows σ _ ⟨F,hf,rfl⟩)
  have hy := (Transfer.physicalDiamond_mem ht hΩ hpos _).mp hx
  dsimp only
  rw [← hmove] at hy ⊢
  have hc := windowOf_compact hf.1
  exact general_shifted K H hB hs h.cone hpos hy
    ((windowOf_smooth F).continuous.integrable_of_hasCompactSupport hc) hc
    (spectralLeg_apply (read_memLp hm hq hcap hf.1)) (read_integrable hm hq hcap hf.1)
    (rapid hm hq hcap hf.1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Angle
end
