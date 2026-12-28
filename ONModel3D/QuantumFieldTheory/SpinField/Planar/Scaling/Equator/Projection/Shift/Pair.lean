module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift.Vertical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift.Covariance


/-!
# Smeared kernel on the closed strip
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift

open Critical QFTInfra.Foundation Inversion ConformalFieldTheory.Ward
open UniqueCFT.Diamond (minkowski time)
open scoped Real Topology


open MeasureTheory Complex UniqueCFT.Modular QFTInfra.WightmanAxiom Set Filter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : JointField 2 E (Fin 2)} {g f : RealTest} {Δ c : ℝ} {z : ℂ}

def pair (g f : RealTest) (A : Point 2 → Point 2 → ℂ) (p : Point 2 × Point 2) : ℂ :=
  (g p.1 : ℂ) * ((f p.2 : ℂ) * A p.1 p.2)

def box (g f : RealTest) : Set (Point 2 × Point 2) := tsupport ⇑g ×ˢ tsupport ⇑f

theorem box_compact (hg : Inside region g) (hf : Inside region f) : IsCompact (box g f) :=
  hg.1.isCompact.prod hf.1.isCompact

theorem outside {p : Point 2 × Point 2} (hp : p ∉ box g f) (A : Point 2 → Point 2 → ℂ) :
    pair g f A p = 0 := by
  by_cases hx : p.1 ∈ tsupport ⇑g
  · have hy : p.2 ∉ tsupport ⇑f := fun hy => hp ⟨hx, hy⟩
    simp [pair, image_eq_zero_of_notMem_tsupport hy]
  · simp [pair, image_eq_zero_of_notMem_tsupport hx]

theorem pair_continuous (hg : Inside region g) (hf : Inside region f)
    {A : Point 2 → Point 2 → ℂ}
    (ha : ∀ x ∈ region, ∀ y ∈ region, ContinuousAt (fun p : Point 2 × Point 2 => A p.1 p.2) (x,y)) :
    Continuous (pair g f A) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hp : p ∈ box g f
  · exact (continuous_ofReal.comp (g.continuous.comp continuous_fst)).continuousAt.mul
      ((continuous_ofReal.comp (f.continuous.comp continuous_snd)).continuousAt.mul
        (ha _ (hg.2 hp.1) _ (hf.2 hp.2)))
  · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [(box_compact hg hf).isClosed.isOpen_compl.eventually_mem hp] with q hq
    exact (outside hq A).symm

theorem pair_integrable (hg : Inside region g) (hf : Inside region f)
    {A : Point 2 → Point 2 → ℂ} (ha : Continuous (pair g f A)) : Integrable (pair g f A) := by
  apply ha.integrable_of_hasCompactSupport
  refine (box_compact hg hf).of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal ?_ (box_compact hg hf).isClosed)
  exact fun _ hp => Classical.byContradiction fun hh => hp (outside hh A)

theorem iterated {A : Point 2 → Point 2 → ℂ} (hi : Integrable (pair g f A)) :
    (∫ p, pair g f A p) = ∫ x, (g x : ℂ) * ∫ y, (f y : ℂ) * A x y := by
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod _ hi]
  simp only [pair, integral_const_mul]

def sample (Δ c : ℝ) (g : RealTest) (hf : Inside region f) (z : ℂ) :=
  pair g (action Δ hf z.re) (vertical Δ c z.im)

def matrix (Δ c : ℝ) (g : RealTest) (hf : Inside region f) (z : ℂ) :=
  ∫ p, sample Δ c g hf z p

theorem sample_real (Δ c : ℝ) (g : RealTest) (hf : Inside region f) (t : ℝ) :
    sample Δ c g hf t = ordered Δ c g (action Δ hf t) := by
  funext p
  rw [sample, pair, ofReal_im, vertical_zero, ofReal_re, ordered]

theorem sample_integrable (ht : TwoPoint J Δ c) (hg : Inside region g) (hf : Inside region f)
    (hz : z ∈ Borchers.strip) : Integrable (sample Δ c g hf z) := by
  rcases hz.1.eq_or_lt with h | h
  · have he : (z.re : ℂ) = z := Complex.ext rfl h
    rw [← he, sample_real]
    exact (ht g _ hg.1 (action_inside Δ hf z.re).1).1
  apply pair_integrable hg (action_inside Δ hf z.re)
  apply pair_continuous hg (action_inside Δ hf z.re)
  intro x hx y hy
  have hd : ContinuousAt
      (fun p : Point 2 × Point 2 => denominatorAt (z.im * I) p.1 p.2) (x,y) :=
    denominator_continuous.continuousAt.comp (f := fun p => (z.im * I, p))
      (continuousAt_const.prodMk_nhds continuousAt_id)
  simp only [vertical, ite_eq_right h.ne']
  exact (continuousAt_const (y := (c : ℂ))).mul
    (hd.cpow (continuousAt_const (y := ((-Δ : ℝ) : ℂ))) (slit_vertical hx hy h hz.2))

theorem sample_top (Δ c : ℝ) (hg : Inside region g) (hf : Inside region f) (t : ℝ) :
    sample Δ c g hf (t + π * I) = pair g (action Δ hf t) (fun x y => topKernel Δ c x y) := by
  funext p
  have hi : ((t : ℂ) + π * I).im = π := by simp
  have hr : ((t : ℂ) + π * I).re = t := by simp
  rw [sample, hi, hr]
  by_cases hp : p ∈ box g (action Δ hf t)
  · rw [pair, pair, vertical_top Δ c (hg.2 hp.1) ((action_inside Δ hf t).2 hp.2)]
  · rw [outside hp, outside hp]

theorem matrix_real (Δ c : ℝ) (g : RealTest) (hf : Inside region f) (t : ℝ) :
    matrix Δ c g hf t = ∫ p, ordered Δ c g (action Δ hf t) p := by rw [matrix, sample_real]

theorem matrix_upper (Δ c : ℝ) (hg : Inside region g) (hf : Inside region f) (t : ℝ) :
    (matrix Δ c g hf (t + π * I)).im = 0 := by
  rw [matrix, sample_top Δ c hg hf t, ← conj_eq_iff_im, ← integral_conj]
  exact integral_congr_ae (Eventually.of_forall fun p => by simp [pair])

theorem matrix_top (ht : TwoPoint J Δ c) (hg : Inside region g) (hf : Inside region f) :
    matrix Δ c g hf (π * I) = topPair Δ c g f := by
  have hi := sample_integrable ht hg hf (Inclusion.top_point 0)
  have he := sample_top Δ c hg hf 0
  rw [ofReal_zero, zero_add, action_zero] at he
  rw [ofReal_zero, zero_add, he] at hi
  rw [matrix, he, iterated hi, topPair]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift
end
