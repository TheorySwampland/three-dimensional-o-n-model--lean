module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Pulse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Packet.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Window

/-! Positive depth points determine the pulse on the physical vacuum.
The image of every compact real test in the spectral Hilbert space
therefore belongs to its prescribed local real subspace. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.TracePulse

open Critical MeasureTheory Set
open Critical.Rotation (EnergyPoint)
open NonGaussian.Harmonic.Spectrum (Law)
open Equator.Rigid.Special.Axis.Embedding (packet packet_total)
open Equator.Rigid.Special.Axis.Crossing (InNet)
open Equator.Rigid.Special.Axis.Vacuum (network)
open UniqueCFT.Modular.Inclusion
open UniqueCFT.GNS.Spectrum.Wick (SameGram)
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {Q : FieldLaw 2} {B : Reflection Q} {F : Entries} {D : ℝ}
    {G : Ground E} {h : Bounds B F D} {A : FieldLaw 2 → ℝ}
    {σ : Measure EnergyPoint} (P : TracePulse G h)

include P

theorem inNet
    (ha : ∀ r > (0:ℝ), ‖h.leg (r/2)‖^2 = (r^6)⁻¹ * A (action (Real.log r) Q))
    (hσ : Law (kernel A Q) σ) :
    ∃ J : Lp ℂ 2 σ →ₗᵢ[ℂ] E, (∀ z, J (packet hσ z) = P.point z) ∧ InNet G J := by
  have hg : SameGram (packet hσ) P.point := fun z w =>
    (P.gram z w).trans (P.spherical.gram ha hσ z w)
  let J := hg.isometry (packet_total hσ)
  have hp (z : Depth) : J (packet hσ z) = P.point z :=
    hg.isometry_apply (packet_total hσ) z
  refine ⟨J,hp,?_⟩
  intro U ho f v hf hc hv hs
  obtain ⟨x,hx,hm,hr⟩ := P.pulse U ho f hf hc hs
  let K := (Submodule.span ℂ (range P.point)).topologicalClosure
  have hmem (w : Lp ℂ 2 σ) : J w ∈ K := by
    refine (packet_total hσ).induction (P := fun z => J z ∈ K)
      ((Submodule.span ℂ (range P.point)).isClosed_topologicalClosure.preimage J.continuous) (fun z => ?_)
      (by rw [map_zero]; exact K.zero_mem) (fun z u hz hu => ?_) (fun c z hz => ?_) w
    · rw [hp]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨z,rfl⟩)
    · rw [map_add]
      exact K.add_mem hz hu
    rw [map_smul]
    exact K.smul_mem c hz
  have he : J v = x := by
    refine Bounded.ext (v := P.point) (hmem v) hm fun z => ?_
    rw [← inner_conj_symm,← inner_conj_symm x,hr z,← hp z,J.inner_map_map,
      packet_read hσ z hf.continuous hc hv]
    congr 1
    apply integral_congr_ae
    filter_upwards with p
    rw [P.pairing ha hσ _ (show (z.1.val:ℂ) + -Complex.I * (p.1:ℂ) ∈ {d : ℂ | 0 < d.re}
      by simp; exact z.1.property)]
  rwa [he]

theorem window (L : Spacetime G)
    (ha : ∀ r > (0:ℝ), ‖h.leg (r/2)‖^2 = (r^6)⁻¹ * A (action (Real.log r) Q))
    (hm : ∀ s, A (action s Q) ≤ A Q) :
    Nonempty (TraceWindow A Q (fun _ => network G)) := by
  obtain ⟨σ,hσ⟩ := P.spherical.joint ha
  obtain ⟨_,_,hl⟩ := P.inNet ha hσ
  exact Scalar.window L.kinematics L.disk L.pulse L.rays L.vacuum L.covariance hσ hl hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.TracePulse
