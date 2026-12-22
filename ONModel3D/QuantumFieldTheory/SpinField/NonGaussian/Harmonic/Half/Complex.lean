module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Half.Time
public import OSReconstruction.vNA.Bochner.SemigroupRoots
public import OSReconstruction.vNA.Spectral.ComplexSemigroup
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIPositiveTimeHilbertRealEdge

/-! Apply the spectral semigroup to normal translations. The positive rational powers fix the same real edge on the full half-space Hilbert space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Half

open Filter MeasureTheory QFTInfra.Foundation Spatial
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (FieldMirror PacketNormal coordinateFieldMirror diagonalFieldMirror negativeDiagonalFieldMirror
   coordinate_packetNormal diagonal_packetNormal negativeDiagonal_packetNormal)
open Critical.Rotation (MirrorState localSide)
open Critical.Vacuum (Gram gramForm)
open scoped ComplexConjugate Topology InnerProductSpace
variable {α : Type*} {f : Filter α} {v : α → ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ} {k l : ℕ}

open scoped NNReal
variable {P : Frame} [f.NeBot] (h : Limit.Joint ν η f v)

theorem time_spectrum (n : Direction P) (t : ℝ) (ht : 0 ≤ t) :
    spectrum ℝ (time h n t ht) ⊆ Set.Icc 0 1 := by
  intro x hx
  have hx0 := spectrum_nonneg_of_nonneg (time_nonneg h n t ht) hx
  refine ⟨hx0,?_⟩
  rcases subsingleton_or_nontrivial (gram h P).Space with hs | hn
  · rw [spectrum.of_subsingleton] at hx
    exact hx.elim
  · have hb := spectrum.norm_le_norm_of_mem hx
    rw [Real.norm_of_nonneg hx0] at hb
    exact hb.trans (time_norm_le h n t ht)

theorem time_eq_nnrpow (n : Direction P) (t : ℝ) (ht : 0 < t) :
    time h n t ht.le = CFC.nnrpow (time h n 1 zero_le_one) t.toNNReal := by
  apply ContinuousLinearMap.ext
  intro x
  let A := time h n 1 zero_le_one
  let f (s : Set.Ioi (0 : ℝ)) := time h n s.val (le_of_lt s.property) x
  let g (s : Set.Ioi (0 : ℝ)) := CFC.nnrpow A s.val.toNNReal x
  have hf : Continuous f := continuous_time_pos h n x
  have hg : Continuous g := continuousOn_iff_continuous_domRestrict.mp
    ((ContinuousLinearMap.apply ℂ (gram h P).Space x).continuous.comp_continuousOn
      (ContinuousLinearMap.continuousOn_nnrpow_posReal A))
  suffices he : f = g from congrFun he ⟨t,ht⟩
  apply OSReconstruction.denseRange_osiiPositiveRatCast.equalizer hf hg
  funext q
  obtain ⟨p,m,hp,hm,hq⟩ := OSReconstruction.osiiPositiveRat_as_nat_fraction q.val q.property
  have hpm : 0 < (p : ℝ) * (m : ℝ)⁻¹ := by positivity
  have he : (⟨(q.val : ℝ),q.property⟩ : Set.Ioi (0 : ℝ)) = ⟨(p : ℝ) * (m : ℝ)⁻¹,hpm⟩ :=
    Subtype.ext (by simpa only [div_eq_mul_inv] using hq)
  change f ⟨(q.val : ℝ),q.property⟩ = g ⟨(q.val : ℝ),q.property⟩
  rw [he]
  have hr := ContinuousLinearMap.semigroup_rational_eq_positive_qroot
    (fun s hs => time h n s hs.le)
    (fun s hs r hr => time_add h n s r hs.le hr.le)
    (fun s hs => time_nonneg h n s hs.le) p m hp hm
  have hcast : Real.toNNReal ((p : ℝ) * (m : ℝ)⁻¹) = (p : ℝ≥0) * (m : ℝ≥0)⁻¹ := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ hpm.le]
    simp
  dsimp only [f,g,A]
  rw [hcast,hr]

def complexTime (n : Direction P) (z : ℂ) : (gram h P).Space →L[ℂ] (gram h P).Space :=
  ContinuousLinearMap.spectralSemigroupComplex (time h n 1 zero_le_one)
    (time_selfAdjoint h n 1 zero_le_one) (time_nonneg h n 1 zero_le_one)
    (time_spectrum h n 1 zero_le_one) z

theorem complexTime_real (n : Direction P) (t : ℝ) (ht : 0 < t) :
    complexTime h n (t : ℂ) = time h n t ht.le := by
  rw [time_eq_nnrpow h n t ht,complexTime]
  exact ContinuousLinearMap.spectralSemigroupComplex_ofReal_eq_nnrpow _ _ _ _ t ht

theorem complexTime_norm_le (n : Direction P) (z : ℂ) (hz : 0 < z.re) :
    ‖complexTime h n z‖ ≤ 2 :=
  ContinuousLinearMap.spectralSemigroupComplex_norm_le _ _ _ _ z hz

theorem differentiable_complexTime_inner (n : Direction P) (x y : (gram h P).Space) :
    DifferentiableOn ℂ (fun z => ⟪x,complexTime h n z y⟫_ℂ) {z : ℂ | 0 < z.re} :=
  ContinuousLinearMap.spectralSemigroupComplex_differentiableOn _ _ _ _ x y

theorem continuous_complexTime (n : Direction P) :
    ContinuousOn (complexTime h n) {z : ℂ | 0 < z.re} :=
  ContinuousLinearMap.spectralSemigroupComplex_continuousOn _ _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Half
end
