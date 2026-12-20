module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Time
public import OSReconstruction.vNA.Bochner.SemigroupRoots
public import OSReconstruction.vNA.Spectral.ComplexSemigroup
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIPositiveTimeHilbertRealEdge

/-! Normal evolution in the right half-plane. We apply the spectral
semigroup of the fixed OS reconstruction library to the common Hilbert
space. Strong continuity identifies its real edge on all vectors via
the positive rational root identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.ReflectedSpace

open scoped InnerProductSpace NNReal

variable {N : ℕ+} {P : Region} {R : Mirror} {M : MomentFamily N} (h : ReflectedSpace M R P)

theorem time_spectrum (n : Normal R P) (t : ℝ) (ht : 0 ≤ t) :
    spectrum ℝ (h.time n t ht) ⊆ Set.Icc 0 1 := by
  intro x hx
  have hx0 := spectrum_nonneg_of_nonneg (h.time_nonneg n t ht) hx
  refine ⟨hx0,?_⟩
  rcases subsingleton_or_nontrivial h.gram.Space with hs | hn
  · rw [spectrum.of_subsingleton] at hx
    exact hx.elim
  · have hb := spectrum.norm_le_norm_of_mem hx
    rw [Real.norm_of_nonneg hx0] at hb
    exact hb.trans (h.time_norm_le n t ht)

theorem time_eq_nnrpow (n : Normal R P) (t : ℝ) (ht : 0 < t) :
    h.time n t ht.le = CFC.nnrpow (h.time n 1 zero_le_one) t.toNNReal := by
  apply ContinuousLinearMap.ext
  intro x
  let A := h.time n 1 zero_le_one
  let f (s : Set.Ioi (0 : ℝ)) := h.time n s.val (le_of_lt s.property) x
  let g (s : Set.Ioi (0 : ℝ)) := CFC.nnrpow A s.val.toNNReal x
  have hf : Continuous f := h.continuous_time_pos n x
  have hg : Continuous g := continuousOn_iff_continuous_domRestrict.mp
    ((ContinuousLinearMap.apply ℂ h.gram.Space x).continuous.comp_continuousOn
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
    (fun s hs => h.time n s hs.le)
    (fun s hs r hr => h.time_add n s r hs.le hr.le)
    (fun s hs => h.time_nonneg n s hs.le) p m hp hm
  have hcast : Real.toNNReal ((p : ℝ) * (m : ℝ)⁻¹) = (p : ℝ≥0) * (m : ℝ≥0)⁻¹ := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ hpm.le]
    simp
  dsimp only [f,g,A]
  rw [hcast,hr]

def complexTime (n : Normal R P) (z : ℂ) : h.gram.Space →L[ℂ] h.gram.Space :=
  ContinuousLinearMap.spectralSemigroupComplex (h.time n 1 zero_le_one)
    (h.time_selfAdjoint n 1 zero_le_one) (h.time_nonneg n 1 zero_le_one)
    (h.time_spectrum n 1 zero_le_one) z

theorem complexTime_real (n : Normal R P) (t : ℝ) (ht : 0 < t) :
    h.complexTime n (t : ℂ) = h.time n t ht.le := by
  rw [h.time_eq_nnrpow n t ht,complexTime]
  exact ContinuousLinearMap.spectralSemigroupComplex_ofReal_eq_nnrpow _ _ _ _ t ht

theorem complexTime_norm_le (n : Normal R P) (z : ℂ) (hz : 0 < z.re) :
    ‖h.complexTime n z‖ ≤ 2 :=
  ContinuousLinearMap.spectralSemigroupComplex_norm_le _ _ _ _ z hz

theorem differentiable_complexTime_inner (n : Normal R P) (x y : h.gram.Space) :
    DifferentiableOn ℂ (fun z => ⟪x,h.complexTime n z y⟫_ℂ) {z : ℂ | 0 < z.re} :=
  ContinuousLinearMap.spectralSemigroupComplex_differentiableOn _ _ _ _ x y

theorem continuous_complexTime (n : Normal R P) :
    ContinuousOn (h.complexTime n) {z : ℂ | 0 < z.re} :=
  ContinuousLinearMap.spectralSemigroupComplex_continuousOn _ _ _ _

theorem continuous_complexTime_joint (n : Normal R P) :
    ContinuousOn (fun q : ℂ × h.gram.Space => h.complexTime n q.1 q.2)
      ({z : ℂ | 0 < z.re} ×ˢ Set.univ) :=
  ContinuousLinearMap.spectralSemigroupComplex_jointlyContinuousOn _ _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.ReflectedSpace
end
