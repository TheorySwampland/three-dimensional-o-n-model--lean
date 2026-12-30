module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Angle.Time
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Angle.Insert
public import UniqueCFT.Conformal.Domain.PlaneBoundaryExtension
public import UniqueCFT.Conformal.Domain.PlaneBoundaryReal
import UniqueCFT.Conformal.Domain.PlaneBoundaryIntegral
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! An insertion between two positive heat intervals. Its real-time average
has the Fourier kernel of the joint test with the averaged field prepended. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Filter MeasureTheory
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open Rigid.Special.Axis
open UniqueCFT.GNS.Spectrum.Wick (physics physicsEval physicsEval_apply exists_compact_integral
  packetTest packetTest_formula packetTest_motion insertFrequency damping totalTail
  totalTail_head physics_prepend pointLaplace pointLaplace_slices)
open UniqueCFT.GNS.Spectrum.Wick renaming spatial → spatialWave
open scoped Topology InnerProductSpace ContDiff

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Integrate tests before or after taking their physical Fourier transform
or applying any continuous vector-valued distribution. -/
theorem test_integral {F : ℝ → Test 2 m} (hc : Continuous F) (hs : HasCompactSupport F)
    (L : Test 2 m →L[ℂ] E) :
    ∃ w : Test 2 m, (∀ p, physics w p = ∫ t, physics (F t) p) ∧ L w = ∫ t, L (F t) := by
  obtain ⟨w,hw⟩ := exists_compact_integral hc hs
  refine ⟨w,fun p => hw (physicsEval p),ext_inner_left ℂ fun x => ?_⟩
  have hi : Integrable (fun t => L (F t)) volume :=
    (L.continuous.comp hc).integrable_of_hasCompactSupport (hs.comp_left (map_zero L))
  exact (hw ((innerSL ℂ x).comp L)).trans ((innerSL ℂ x).integral_comp_comm hi)

namespace Mark

variable {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M} (b : Mark hm)

/-- Replace the time factor of a mark, leaving the plane multiplier unchanged. -/
def retime {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : Mark hm :=
  { b with temporal := f, temporal_smooth := hf, temporal_compact := hc }

def bump : ContDiffBump (0 : ℝ) := ⟨1,2,one_pos,one_lt_two⟩

/-- A test whose slice at zero is precisely the spatial factor of the mark. -/
def plate : RealTest := (b.retime bump.contDiff bump.hasCompactSupport).test

theorem test_compact : HasCompactSupport ⇑b.test :=
  Transfer.separatedTest_compact _ _ _ _

theorem spatial_test (s : ℝ) (y : Fin 2 → ℝ) :
    spatialWave b.test s y = (b.temporal s : ℂ) * spatialWave b.plate 0 y := by
  have hb : bump 0 = 1 := bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le)
  rw [spatialWave,spatialWave,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have he (s : ℝ) : (Reading.event (Fin.cons s x)).2 = WithLp.toLp 2 x := by
    ext i
    change (Fin.cons s x : Point 2) i.succ = x i
    rw [Fin.cons_succ]
  simp only [plate,retime,test,Transfer.separatedTest_apply,he,Fin.cons_zero,hb,one_mul,Complex.ofReal_mul]
  ring

theorem pointLaplace_test (p : Point 2) :
    pointLaplace b.test p = ∫ t : ℝ, damping t (p 0) *
      ((b.temporal t : ℂ) * spatialWave b.plate 0 (Fin.tail p)) := by
  rw [pointLaplace_slices b.test b.test_compact]
  simp_rw [b.spatial_test]

theorem prepend_physics (q : Test 2 m) (p : Config 2 (m+1)) :
    physics (b.entry.2.prependField q) p =
      ∫ t : ℝ, UniqueCFT.GNS.Spectrum.Wick.realPhase t (p 0 0) *
        ((b.temporal t : ℂ) * spatialWave b.plate 0 (Fin.tail (p 0))) * physics q (Fin.tail p) := by
  rw [physics_prepend b.test b.test_compact q (b.entry.2.prependField q) (fun x => ?_) p]
  · simp_rw [b.spatial_test]
  · rw [SchwartzMap.prependField_apply]
    rfl

/-- Real smearing of the insertion between two positive heats. -/
theorem packet_average {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (ψ q : Test 2 m)
    (hq : ∀ p ∈ Momenta m, physics q p = damping d (totalTail p) * physics ψ p)
    (L : Test 2 (m+1) →L[ℂ] E) :
    ∃ w : Test 2 (m+1), (∀ p ∈ Momenta (m+1), physics w p =
      damping c (totalTail p) * physics (b.entry.2.prependField q) p) ∧
      L w = ∫ t : ℝ, b.temporal t • L (packetTest b.plate 0 t c d ψ) := by
  have ht : Continuous (fun t => packetTest b.plate 0 t c d ψ) :=
    continuous_iff_continuousAt.mpr fun _ =>
      packetTest_motion b.plate ψ continuousAt_const continuousAt_id continuousAt_const
        continuousAt_const hc hd
  obtain ⟨w,hw,hL⟩ := test_integral (b.temporal_smooth.continuous.smul ht)
    b.temporal_compact.smul_right L
  refine ⟨w,fun p hp => ?_,hL.trans (integral_congr_ae (.of_forall fun t => ?_))⟩
  · rw [hw,b.prepend_physics,totalTail_head,← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t => ?_)
    change physics (b.temporal t • packetTest b.plate 0 t c d ψ) p = _
    rw [show ∀ (a : ℝ) (w : Test 2 (m+1)), a • w = (a : ℂ) • w from
      fun a w => (Complex.coe_smul a w).symm,map_smul,smul_apply,smul_eq_mul,
      packetTest_formula _ _ _ hc hd _ _ (Momenta.positive hp),insertFrequency,hq _ (Momenta.tail hp)]
    ring
  · exact (L.restrictScalars ℝ).map_smul _ _

end Mark

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
