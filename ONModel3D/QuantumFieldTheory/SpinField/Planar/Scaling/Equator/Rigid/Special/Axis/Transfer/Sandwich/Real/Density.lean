module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Sandwich.Real.Locate
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Concentrate
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Slab
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVApproxIdentityConvolution

/-! Shrinking product letters test every compactly supported Schwartz distribution in the unit diamond. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe.Letter

open Filter MeasureTheory Metric QFTInfra.Foundation QFTInfra.WightmanAxiom Set
open OSReconstruction.OSIIChapterV (SchwartzTimeApproximateIdentity)
open SCV (translateSchwartz translateSchwartz_apply)
open Projection.Inversion (region)
open Turn (Event)
open scoped Topology

private theorem test_center (i : Fin 2) (n : ℕ) (x z : Point 2) :
    (⟨i,n,Reading.event x⟩ : Letter).test z = (⟨i,n,0⟩ : Letter).test (z-x) := by
  rw [test_translate,test_translate,Reading.event.map_sub,sub_zero]

private theorem support_test_zero (i : Fin 2) (n : ℕ) :
    Function.support (⇑(⟨i,n,0⟩ : Letter).test) ⊆ ball 0 (1/((n:ℝ)+1)) := by
  intro x hx
  change (⟨i,n,0⟩ : Letter).test x ≠ 0 at hx
  rw [test_apply] at hx
  have ht : x 0 ∈ Function.support (Margin.slabTime n) := by
    change Margin.slabTime n (x 0) ≠ 0
    simpa only [temporal,Prod.fst_zero,sub_zero] using left_ne_zero_of_mul hx
  have hp : (Reading.event x).2 ∈ Function.support (Margin.spatialWindow n) := by
    change Margin.spatialWindow n (Reading.event x).2 ≠ 0
    simpa only [spatial,Trace.bump,Prod.snd_zero,sub_zero] using right_ne_zero_of_mul hx
  change x 0 ∈ Function.support ((Margin.timeBump n).normed volume) at ht
  change (Reading.event x).2 ∈ Function.support ((Margin.spatialBump n).normed volume) at hp
  rw [(Margin.timeBump n).support_normed_eq] at ht
  rw [(Margin.spatialBump n).support_normed_eq] at hp
  rw [mem_ball_zero_iff,pi_norm_lt_iff (by positivity : 0 < (1/((n:ℝ)+1)))]
  intro j
  refine Fin.cases (mem_ball_zero_iff.mp ht) (fun l => ?_) j
  exact (PiLp.norm_apply_le (Reading.event x).2 l).trans_lt (mem_ball_zero_iff.mp hp)

theorem tsupport_test_center (i : Fin 2) (n : ℕ) (x : Point 2) :
    tsupport (⇑(⟨i,n,Reading.event x⟩ : Letter).test) ⊆ closedBall x (1/((n:ℝ)+1)) := by
  refine closure_minimal ?_ isClosed_closedBall
  intro z hz
  change (⟨i,n,Reading.event x⟩ : Letter).test z ≠ 0 at hz
  rw [test_center] at hz
  have h := support_test_zero i n hz
  rw [mem_ball_zero_iff] at h
  exact mem_closedBall.mpr ((dist_eq_norm z x).trans_le h.le)

private theorem integral_test_zero (i : Fin 2) (n : ℕ) : (∫ x, (⟨i,n,0⟩ : Letter).test x) = 1 := by
  calc
    _ = ∫ x : Point 2, Margin.concentratingWindow n (Reading.event x) := by
      refine integral_congr_ae (.of_forall fun x => ?_)
      rw [test_translate,sub_zero]
    _ = _ :=
      (Reading.event_preserving.integral_comp Reading.event.toHomeomorph.toMeasurableEquiv.measurableEmbedding
        (Margin.concentratingWindow n)).trans (Margin.concentratingWindow_mass n)

private def letterIdentity (i : Fin 2) : SchwartzTimeApproximateIdentity 3 where
  test n := (⟨i,n,0⟩ : Letter).entry.2
  radius n := 1/((n:ℝ)+1)
  nonnegative n x := by
    change 0 ≤ ((↑((⟨i,n,0⟩ : Letter).test x) : ℂ)).re
    rw [Complex.ofReal_re]
    exact test_nonneg _ x
  real n x := Complex.ofReal_im _
  integral_one n := by
    change (∫ x : Point 2, ((⟨i,n,0⟩ : Letter).test x : ℂ)) = 1
    rw [integral_complex_ofReal,integral_test_zero,Complex.ofReal_one]
  compact n := by
    have ht := (⟨i,n,0⟩ : Letter).test_compact
    refine HasCompactSupport.of_support_subset_isCompact ht ?_
    intro x hx
    exact subset_tsupport _ fun hz => hx (show ((⟨i,n,0⟩ : Letter).test x : ℂ) = 0 by rw [hz,Complex.ofReal_zero])
  support n := by
    intro x hx
    exact support_test_zero i n (fun hz => hx (show ((⟨i,n,0⟩ : Letter).test x : ℂ) = 0 by rw [hz,Complex.ofReal_zero]))
  radius_tendsto := tendsto_one_div_add_atTop_nhds_zero_nat

private theorem translate_entry (i : Fin 2) (n : ℕ) (x : Point 2) :
    translateSchwartz (-x) ((letterIdentity i).test n) = (⟨i,n,Reading.event x⟩ : Letter).entry.2 := by
  ext z
  rw [translateSchwartz_apply]
  change ((⟨i,n,0⟩ : Letter).test (z + -x) : ℂ) =
    ((⟨i,n,Reading.event x⟩ : Letter).test z : ℂ)
  rw [test_center,sub_eq_add_neg]

theorem dense_of_eventually (i : Fin 2) {f : SchwartzMap (Point 2) ℂ} (hf : HasCompactSupport ⇑f)
    (L : SchwartzMap (Point 2) ℂ →L[ℂ] ℂ)
    (h : ∀ᶠ n : ℕ in atTop, ∀ x ∈ tsupport ⇑f,
      L (⟨i,n,Reading.event x⟩ : Letter).entry.2 = 0) : L f = 0 := by
  have ht := (letterIdentity i).tendsto_integral_apply_translate_test_mul f hf L
  have hz : (fun n => ∫ x : Point 2, L (translateSchwartz (-x) ((letterIdentity i).test n)) * f x)
      =ᶠ[atTop] fun _ => 0 := by
    filter_upwards [h] with n hn
    refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
    change L (translateSchwartz (-x) ((letterIdentity i).test n)) * f x = 0
    by_cases hx : f x = 0
    · rw [hx,mul_zero]
    · rw [translate_entry,hn x (subset_tsupport _ hx),zero_mul]
  exact tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds hz

theorem dense (i : Fin 2) {f : SchwartzMap (Point 2) ℂ} (hf : HasCompactSupport ⇑f)
    (hs : tsupport ⇑f ⊆ region) (L : SchwartzMap (Point 2) ℂ →L[ℂ] ℂ)
    (h : ∀ n p, (⟨i,n,p⟩ : Letter).Local → L (⟨i,n,p⟩ : Letter).entry.2 = 0) : L f = 0 := by
  refine dense_of_eventually i hf L ?_
  filter_upwards [local_eventually_complex hf hs] with n hn x hx
  apply h n _ (hn (Reading.event x) ?_ i)
  change Reading.event x ∈ tsupport (⇑f ∘ Reading.event.toHomeomorph.symm)
  rw [tsupport_comp_eq_preimage,Reading.event.toHomeomorph.preimage_symm]
  exact mem_image_of_mem _ hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe.Letter
end
