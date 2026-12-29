module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.AffineOrdered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.SpectralSector
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Boundary
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length

/-! The ordered pair of a pure-power cluster law is the Gram form of its actual spectral legs. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open Critical Critical.Interaction Collision MeasureTheory NonGaussian QFTInfra.Foundation
open QFTInfra.WightmanAxiom
open Critical.Rotation (EnergyPoint)
open NonGaussian.Harmonic.Spectrum (Law)
open Projection.Inversion (TwoPoint ordered)
open scoped InnerProductSpace

variable {σ : Measure EnergyPoint} {Δ C : ℝ}

theorem spectralLeg_ordered {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : JointField 2 E (Fin 2)} {V : Lp ℂ 2 σ →ₗᵢ[ℂ] E}
    (hV : Reading.Realizes J V)
    (hm : ∀ f : RealTest, HasCompactSupport ⇑f → MemLp (Reading.read (windowOf f)) 2 σ)
    (ht : TwoPoint J Δ C) {f g : RealTest} (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g) :
    Integrable (ordered Δ C f g) ∧
      ⟪spectralLeg σ f, spectralLeg σ g⟫_ℂ = ∫ u, ordered Δ C f g u := by
  obtain ⟨hi,he⟩ := ht f g hf hg
  refine ⟨hi,?_⟩
  rw [← V.inner_map_map, spectralLeg_leg hV hm f hf, spectralLeg_leg hV hm g hg, he]

theorem spectralLeg_ordered_of_power {ν : State} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hM : Reconstructs Q M W) (h : Law (spatial Q) σ)
    (hΔ : 0 < Δ) (hΔ' : Δ < 1) (hC : 0 < C)
    (hpower : ∀ r > (0 : ℝ), line Q r = C * r ^ (-(2 * Δ)))
    {f g : RealTest} (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g) :
    Integrable (ordered Δ C f g) ∧
      ⟪spectralLeg σ f, spectralLeg σ g⟫_ℂ = ∫ u, ordered Δ C f g u := by
  have hc : line Q 1 = C := by
    simpa only [Real.one_rpow,mul_one] using hpower 1 one_pos
  have hmajor (r : ℝ) (hr : 0 < r) : line Q r ≤ line Q 1 * r ^ (-(2 * Δ)) :=
    le_of_eq (by rw [hpower r hr,hc])
  have hy := hc.symm ▸ hC
  have hk := (Projection.intrinsic hM).1
  have hd (x y : Point 2) (hxy : x ≠ y) := Reading.pair_difference hν hS hp hQ hxy
  have hpair (x y : Point 2) (hxy : x ≠ y) :
      Magnetic.kernel Q 2 ![0,0] ![x,y] = C * powerKernel Δ x y := by
    rw [Rigid.radial hν hS hp hQ hxy, hpower _ (radius_pos (sub_ne_zero.mpr hxy)),
      powerKernel, neg_mul]
  obtain ⟨E,hE,hI,hK,J,hr,had,_,hw⟩ := hM.2.2.2.1.vacuum
  let := hE
  let := hI
  let := hK
  obtain ⟨V,hV⟩ := Reading.realize hM.2.2.1 hk hd h hw hr (had 0)
    (energy_marginal hν hS hp hQ h) (mul_pos two_pos hΔ) (capped hν hS hp hQ hy hmajor)
  have hm (u : RealTest) (hu : HasCompactSupport ⇑u) :=
    Reading.read_mem hM.2.2.1 hk hd h (windowOf_smooth u) (windowOf_compact hu)
  exact spectralLeg_ordered hV hm (Rigid.twoPoint hw hr (had 0) hM.2.2.1 hk hpair hΔ.le hΔ') hf hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
