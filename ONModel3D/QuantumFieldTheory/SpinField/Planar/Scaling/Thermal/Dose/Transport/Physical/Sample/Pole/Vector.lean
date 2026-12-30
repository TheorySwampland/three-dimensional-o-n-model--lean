module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Pole.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Path.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Translate

/-! The planar vectors use the same field unit as the radial Gram
form. Their Kelvin mates are future vectors even when the time order
of their component windows is lost under inversion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Pole

open Critical
open QFTInfra.Foundation hiding radius
open Critical.Interaction (radius)
open Collision.Mirror (point point_apply reflect reflect_apply point_involutive reflect_involutive)
open Planar.Recovery.Layer.Match.Sphere.Reflection
  (axis chart half place_apply shifted_good kelvin_pole chart_kelvin radius_axis)
open Stress.Multiple.Expansion.Window (kelvin kelvin_acts placeTest placeTest_apply Valid)
open UniqueCFT.Kelvin (Good inv)
open Equator.Quiet.Level (swapPoint swapTest swapTest_support swapPoint_zero swapTest_compact)
open UniqueCFT (OrderedTest)
open UniqueCFT.GNS.Spectrum.Wick (shiftWord)

variable {Δ s t : ℝ} {f : RealTest} {n : ℕ}

open MeasureTheory
open Equator.Rigid (normalizedKernel normalizedLaw)
open Stress (magneticExtension)
open Stress.Multiple.Expansion.Window (Block)
open Uniqueness.Rank.Radial.Wall (RealizesRow)
open Uniqueness.Rank.Radial.Wall.Read (block gain)
open Planar.Recovery.Layer.Match.Sphere (Row)
open scoped InnerProductSpace

variable {m : ℕ} {Q : FieldLaw 2}

open Equator.Quiet.Level (sampleWord sampleWord_ae sampleWord_future)
open Equator.Quiet.Level.Disk (move_component kelvinChange kelvin_pairs)
open Equator.Rigid.Special.Axis.MagneticNet (spin_product_memLp_eight)
open FirstZero (RegularLaw)
open Planar.Recovery.Plane (project future past halfSpace recordSpace futureSpace)
open Planar.Recovery.Plane.Embedding (pull)
open Planar.Recovery.Strong.Magnetic (info evaluate)
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroMirror_component)
open Selection.Letter.Packet.Field.Annulus renaming move → translateField
open Stress.Geometry.Probe (component_compact component_support)

variable (hQ : RegularLaw Q) (l : Fin n → Fin 2) (a : Fin n → RealTest)

theorem row_apply (ω : Field 2) :
    (row Q l a).apply ω = ∏ i, gain Q * ω (componentTest (l i) (a i)) := rfl

include hQ in
theorem square : MemLp (fun ω => ((row Q l a).apply ω : ℂ)) 2 Q.toMeasure := by
  have hi := (spin_product_memLp_eight hQ
    (fun i => componentTest (l i) (a i))).mono_exponent (p := 2) (by norm_num)
  have hr : MemLp (fun ω => (row Q l a).apply ω) 2 Q.toMeasure := by
    simp only [row_apply,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact hi.const_mul _
  exact Complex.ofRealCLM.comp_memLp' hr

def probe : Lp ℂ 2 Q.toMeasure := (square hQ l a).toLp _

theorem probe_ae : ⇑(probe hQ l a) =ᵐ[Q.toMeasure] fun ω => ((row Q l a).apply ω : ℂ) :=
  (square hQ l a).coeFn_toLp

theorem probe_future (ha : ∀ i, Forward (a i)) : probe hQ l a ∈ futureSpace Q := by
  have hm : Measurable[info future] (row Q l a).apply := by
    simp only [show (row Q l a).apply = fun ω =>
      ∏ i, gain Q * ω (componentTest (l i) (a i)) from rfl]
    refine Finset.measurable_prod _ fun i _ => measurable_const.mul ?_
    exact evaluate (component_compact (l i) (ha i).compact)
      (fun _ hx => (ha i).positive _ (component_support _ _ hx))
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr
    ((Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable.congr (probe_ae hQ l a).symm)

theorem probe_source (u : OrderedTest n) :
    probe hQ l (source u) = ((gain Q ^ n : ℝ) : ℂ) • sampleWord hQ l u := by
  apply Lp.ext
  filter_upwards [probe_ae hQ l (source u),sampleWord_ae hQ l u,
    Lp.coeFn_smul ((gain Q ^ n : ℝ) : ℂ) (sampleWord hQ l u)] with ω h₁ h₂ h₃
  rw [h₁,h₃,Pi.smul_apply,h₂,smul_eq_mul,row_apply,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,Complex.ofReal_mul]
  rfl

theorem probe_kelvin (hc : Stress.ConformalLaw Q Δ)
    (hm : halfSpace Q future ⊓ halfSpace Q past = recordSpace Q)
    (u : OrderedTest n) :
    (kelvinChange hc hm).act (project Q (probe hQ l (source (shiftWord (by norm_num : (0:ℝ) ≤ 9) u)))) =
      project Q (probe hQ l (facing Δ ∘ source u)) := by
  have hf : source (shiftWord (by norm_num : (0:ℝ) ≤ 9) u) = advance 9 ∘ source u :=
    funext fun i => word_advance _ _ _
  rw [hf]
  let g := fun x : Fin n → ℝ => ((∏ i, gain Q * x i : ℝ) : ℂ)
  have hg : Measurable g := Complex.continuous_ofReal.measurable.comp
    (Finset.measurable_prod _ fun i _ => measurable_const.mul (measurable_pi_apply _))
  have h := kelvin_pairs hc hm l (advance 9 ∘ source u) (fun i => (forward u i).after) g hg
  exact (h.congr (probe_ae hQ l _).symm (probe_ae hQ l _).symm).project

theorem probe_move (hs : MeasurePreserving (translateField (Pi.single 0 s)) Q.toMeasure Q.toMeasure) :
    pull hs (probe hQ l a) = probe hQ l (advance s ∘ a) := by
  refine Lp.ext ((Lp.coeFn_compMeasurePreserving _ hs).trans
    ((hs.quasiMeasurePreserving.ae_eq_comp (probe_ae hQ l a)).trans
      (Filter.EventuallyEq.trans ?_ (probe_ae hQ l _).symm)))
  refine .of_forall fun ω => congrArg Complex.ofReal ?_
  rw [row_apply,row_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  change gain Q * ω (SchwartzMap.compSubConstCLM ℝ (Pi.single 0 s) (componentTest (l i) (a i))) = _
  exact congrArg (gain Q * ·) (congrArg ω (move_component (Pi.single 0 s) (l i) (a i)))

theorem probe_flip (hs : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure) :
    pull hs (probe hQ l a) = probe hQ l (reflect 0 ∘ a) := by
  refine Lp.ext ((Lp.coeFn_compMeasurePreserving _ hs).trans
    ((hs.quasiMeasurePreserving.ae_eq_comp (probe_ae hQ l a)).trans
      (Filter.EventuallyEq.trans ?_ (probe_ae hQ l _).symm)))
  refine .of_forall fun ω => congrArg Complex.ofReal ?_
  rw [row_apply,row_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact congrArg (gain Q * ·) (zeroMirror_component ω (l i) (a i))

theorem probe_inner (k : Fin m → Fin 2) (b : Fin m → RealTest) :
    (⟪probe hQ l a,probe hQ k b⟫_ℂ).re = Row.pair Q (row Q l a) (row Q k b) := by
  suffices he : ⟪probe hQ l a,probe hQ k b⟫_ℂ = ↑(Row.pair Q (row Q l a) (row Q k b)) by
    rw [he,Complex.ofReal_re]
  rw [L2.inner_def,Row.pair,← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [probe_ae hQ l a,probe_ae hQ k b] with ω hx hy
  rw [hx,hy,RCLike.inner_apply',starRingEnd_apply,Complex.ofReal_mul]
  simp only [Complex.star_def,Complex.conj_ofReal]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Pole
end
