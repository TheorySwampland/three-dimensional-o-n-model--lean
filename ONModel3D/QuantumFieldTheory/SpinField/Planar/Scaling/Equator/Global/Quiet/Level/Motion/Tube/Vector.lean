module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Tube.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Tube.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Angle.Kernel
import Mathlib.MeasureTheory.Integral.Pi

/-! The Wightman vector of an ordered rapidity packet is holomorphic
between its two real-time edges. Its central line is Euclidean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Tube

open Complex MeasureTheory Filter Set
open UniqueCFT.Modular.Bisognano (Flat partialAt Amplitude)
open scoped ContDiff Topology
open Critical QFTInfra.Foundation QFTInfra.WightmanAxiom
open Critical.Rotation (productTest productTest_apply)
open UniqueCFT.GNS (flatPoint dual_of_tailMomentum)
open UniqueCFT.GNS.Spectrum.Wick (physics physics_apply)
open UniqueCFT.Modular.Bisognano (frequencyCutoff spectral spectral_nonempty thickening
  frequency_cutoff RapidFamily cutoff_value physicalTest physicalTest_fourier)
open scoped Real

variable {n : ℕ} {s : ℝ}

structure Windows (f : Fin n → RealTest) : Prop where
  compact : ∀ i, HasCompactSupport ⇑(f i)
  small : ∀ i, ∀ x ∈ tsupport ⇑(f i), narrow x
  apart : ∀ i j, i < j → ∀ x ∈ tsupport ⇑(f i), ∀ y ∈ tsupport ⇑(f j), high x < low y

def box (f : Fin n → RealTest) : Set (Config 2 n) :=
  Set.pi univ (fun i => tsupport ⇑(f i))

variable {f : Fin n → RealTest}

theorem Windows.compact_box (h : Windows f) : IsCompact (box f) :=
  isCompact_univ_pi fun i => (h.compact i).isCompact

theorem Windows.ordered (h : Windows f) {x : Config 2 n} (hx : x ∈ box f) : Ordered x :=
  ⟨fun i => h.small i _ (hx i (mem_univ _)),fun i j hij =>
    h.apart _ _ hij _ (hx i (mem_univ _)) _ (hx j (mem_univ _))⟩

theorem Windows.support (h : Windows f) : tsupport ⇑(productTest f) ⊆ box f := by
  refine closure_minimal (fun x hx i _ => subset_tsupport _ ?_) h.compact_box.isClosed
  intro he
  exact hx (by rw [productTest_apply,Finset.prod_eq_zero (Finset.mem_univ i) he,ofReal_zero])

def wave (s : ℝ) (z : ℂ) (p x : Point 2) : ℂ :=
  exp (s * I * ∑ j, (p j : ℂ) * point z x j)

def slot (s : ℝ) (f : RealTest) (z : ℂ) (p : Point 2) : ℂ :=
  ∫ x, (f x : ℂ) * wave s z p x

def kernel (s : ℝ) (f : Fin n → RealTest) (z : ℂ) (p : Config 2 n) : ℂ :=
  ∏ i, slot s (f i) z (p i)

theorem nonzero (hs : 0 < s) : (s : ℂ) * I ≠ 0 :=
  mul_ne_zero (ofReal_ne_zero.mpr hs.ne') I_ne_zero

def data (hs : 0 < s) (f : Fin n → RealTest) (z : ℂ) (p : Flat (n * (2+1))) : ℂ :=
  ((frequencyCutoff n).val p : ℂ) *
    (chartPhase n (nonzero hs)).transform (flattenCLEquivReal n (2+1) '' box f)
      (fun _ => flatten (productTest f)) z p

theorem Windows.rapid (h : Windows f) (hs : 0 < s) : RapidFamily (data hs f) band := by
  have ha := flatten_amplitude h.compact_box h.support
  have hw : AnalyticWeight (flattenCLEquivReal n (2+1) '' box f)
      (fun _ : ℂ => ⇑(flatten (productTest f))) :=
    ⟨⟨ha.compact,ha.smooth.comp contDiff_snd,fun _ => ha.support⟩,fun _ => differentiable_const _⟩
  have hp : Packet (chartPhase n (nonzero hs)) (flattenCLEquivReal n (2+1) '' box f)
      (thickening (spectral n)) (data hs f) := Packet.atom (P := chartPhase n (nonzero hs)) (frequency_cutoff n) hw
  refine hp.rapid ha.compact (spectral_nonempty n) ?_
  rintro z hz p hp _ ⟨x,hx,rfl⟩
  refine angle_sign hz hs hp ?_
  rw [flatPoint,ContinuousLinearEquiv.symm_apply_apply]
  exact h.ordered hx

theorem data_kernel (h : Windows f) (hs : 0 < s) (z : ℂ) {p : Config 2 n} (hp : p ∈ Momenta n) :
    data hs f z (flattenCLEquivReal n (2+1) p) = kernel s f z p := by
  have ha := flatten_amplitude h.compact_box h.support
  have hw : Weight (flattenCLEquivReal n (2+1) '' box f) (fun _ : ℂ => ⇑(flatten (productTest f))) :=
    ⟨ha.compact,ha.smooth.comp contDiff_snd,fun _ => ha.support⟩
  have ht : flattenCLEquivReal n (2+1) p ∈ spectral n := by
    refine dual_of_tailMomentum fun i => ?_
    rw [flatPoint,ContinuousLinearEquiv.symm_apply_apply]
    exact hp i
  rw [data,cutoff_value _ ht,ofReal_one,one_mul,Phase.transform_full _ hw,
    integral_flatten_change_of_variables,kernel]
  unfold slot
  rw [← integral_fin_nat_prod_volume_eq_prod (E := fun _ => Point 2)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [flatten_apply,productTest_apply,Complex.ofReal_prod,Phase.plane]
  simp only [chartPhase,angle_sum,flatPoint,ContinuousLinearEquiv.symm_apply_apply,wave,
    Finset.mul_sum,Complex.exp_sum,Finset.prod_mul_distrib,mul_comm]

def middle : Set ℂ := {z | z.re < 0 ∧ 0 < z.im ∧ z.im < π}

theorem middle_open : IsOpen middle :=
  (isOpen_lt continuous_re continuous_const).inter
    ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const))

theorem band_closed : IsClosed band :=
  (isClosed_le continuous_re continuous_const).inter
    ((isClosed_le continuous_const continuous_im).inter (isClosed_le continuous_im continuous_const))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)}
    (hr : A.IsRegular) (ha : ∀ i, A.adjoint i = i) (hw : A.Represents W)

/-- Holomorphic vector with the prescribed angular kernel on the spectral cone. -/
theorem exists_packet (l : Fin n → Fin 2) (h : Windows f) (hs : 0 < s) :
    ∃ F : ℂ → E, DifferentiableOn ℂ F middle ∧ ContinuousOn F band ∧
      ∀ z ∈ band, Carries hr ha hw l (kernel s f z) (F z) := by
  let R := h.rapid hs
  let B := (joint hr ha hw l).comp (physicalTest n)
  refine ⟨fun z => B (R.test z),R.diff B middle_open fun z hz => ⟨hz.1.le,hz.2.1.le,hz.2.2.le⟩,
    R.cont B band_closed,fun z hz => ⟨physicalTest n (R.test z),rfl,fun p hp => ?_⟩⟩
  rw [physics_apply]
  have hf : OSReconstruction.flattenSchwartzNPoint (d := 2) (physicalTest n (R.test z)) =
      _root_.flattenSchwartzNPoint (d := 2) (physicalTest n (R.test z)) := by
    ext
    rfl
  rw [hf,physicalTest_fourier]
  exact (R.test_apply hz _).trans (data_kernel h hs z hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Tube
