module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive.Reflect

/-! A common punctured radial chart for all pairs in a compact set.
The chart also contains both orientations of the corresponding
diameters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter Stress.Geometry Matrix
open scoped Topology RealInnerProductSpace

open MeasureTheory Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Insertion.Radial (Space Good Word state vector pairing inner_vector)

variable {K : Kernel 2} {Δ B h : ℝ} {μ : FieldLaw 2}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}


abbrev Points := Point 2 × Point 2

def mid (z : Points) := half z.1 z.2

structure Frame (z : Points) (r : ℝ) : Prop where
  fits : Fits z.1 z.2 r
  small : r * radius (mid z) < 1 / 4

variable {z₀ : Points} {r t : ℝ}

theorem Frame.diameter (hf : Frame z₀ r) : Fits (mid z₀) (-(mid z₀)) r := by
  have he := hf.small.trans (by norm_num : (1:ℝ)/4 < 1)
  exact ⟨hf.fits.proper.center, he, by rw [radius_neg]; exact he⟩

theorem continuous_mid : Continuous mid := by
  unfold mid half
  fun_prop

def Regular (J : Set Points) : Prop := ∀ z ∈ J, Proper z.1 z.2

theorem exists_frame {J : Set Points} (hJ : IsCompact J) (hP : Regular J) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ z ∈ J, Frame z r := by
  let f := fun z : Points => radius z.1 + radius z.2 + radius (mid z)
  have hf : Continuous f := ((continuous_radius.comp continuous_fst).add
    (continuous_radius.comp continuous_snd)).add (continuous_radius.comp continuous_mid)
  obtain ⟨C,hC⟩ := hJ.exists_bound_of_continuousOn hf.continuousOn
  let R := 8 * (1 + |C|)
  have hR : 0 < R := by unfold R; positivity
  refine ⟨R⁻¹, inv_pos.mpr hR, inv_lt_one_of_one_lt₀ ?_, ?_⟩
  · unfold R
    linarith [abs_nonneg C]
  intro z hz
  have he := (le_abs_self (f z)).trans ((hC z hz).trans (le_abs_self C))
  dsimp only [f] at he
  have h₁ := radius_pos (hP z hz).1
  have h₂ := radius_pos (hP z hz).2.1
  have h₃ : 0 < radius (mid z) := radius_pos (half_ne (hP z hz).2.2)
  refine ⟨⟨hP z hz, ?_, ?_⟩, ?_⟩ <;>
    rw [inv_mul_lt_iff₀ hR] <;> unfold R <;> linarith

theorem scaled_continuous (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hp : Fits z₀.1 z₀.2 r) (ht : 0 < t) (htr : t ≤ r) :
    ContinuousAt (fun z : Points => scaled K Δ z.1 z.2 t) z₀ := by
  have hq : Continuous (fun z : Points => places z.1 z.2 t) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp only [places] <;> fun_prop
  have hi (i : Fin 2) : ContinuousAt (fun z : Points => t ^ (2*Δ) •
      state (magneticExtension K) Δ ![i,i] (places z.1 z.2 t)) z₀ := by
    exact (continuousAt_const (y := t ^ (2*Δ))).smul ((Insertion.Radial.state_smooth hc ![i,i]
      (hp.good ht htr)).continuousAt.comp (f := fun z : Points => places z.1 z.2 t) hq.continuousAt)
  simp only [scaled, Fin.sum_univ_two]
  exact (hi 0).add (hi 1)

def backwards (z : Points) : Points := (-z.2,-z.1)
def endpointsAt (z : Points) : Points := (mid z, -mid z)

theorem odd_continuous (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hf : Frame z₀ r) (ht : 0 < t) (htr : t ≤ r) :
    ContinuousAt (fun z : Points => oddPart K Δ z.1 z.2 t) z₀ := by
  have hb : Continuous backwards := continuous_snd.neg.prodMk continuous_fst.neg
  exact (scaled_continuous hc hf.fits ht htr).sub
    ((scaled_continuous (z₀ := backwards z₀) hc hf.fits.reverse ht htr).comp hb.continuousAt)

theorem even_continuous (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hf : Frame z₀ r) (ht : 0 < t) (htr : t ≤ r) :
    ContinuousAt (fun z : Points => even K Δ z.1 z.2 t) z₀ := by
  have hb : Continuous backwards := continuous_snd.neg.prodMk continuous_fst.neg
  have he : Continuous endpointsAt := continuous_mid.prodMk continuous_mid.neg
  exact ((scaled_continuous hc hf.fits ht htr).add
    ((scaled_continuous (z₀ := backwards z₀) hc hf.fits.reverse ht htr).comp hb.continuousAt)).sub
    ((continuousAt_const (y := (2:ℝ))).smul ((scaled_continuous (z₀ := endpointsAt z₀)
      hc hf.diameter ht htr).comp he.continuousAt))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive
end
