module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Word
public import UniqueCFT.Conformal.Diamond.RealTime
import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward.Flow.Parameter
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Dense local windows from one time profile

A compact profile of unit integral acts only in the physical time
coordinate. Its width tends to zero through positive values. The
averages of any fixed window have common compact support and
eventually lie in every open neighborhood of its original support.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Smear

open Critical QFTInfra.Foundation Filter MeasureTheory
open UniqueCFT.Diamond (time)
open scoped ContDiff Topology

def average (ρ : ℝ → ℝ) (f : RealTest) (t : ℝ) (x : Point 2) :=
  ∫ y, ρ y * f (x - (t*y) • time)

def family (ρ : ℝ → ℝ) : Set RealTest :=
  {g | ∃ f : RealTest, HasCompactSupport ⇑f ∧ ∃ t > (0:ℝ), ⇑g = average ρ f t}

variable {ρ : ℝ → ℝ} {f : RealTest} {D : Set (Point 2)}

def move (t : ℝ) (p : Point 2 × ℝ) := p.1 + (t*p.2) • time

theorem support (hc : HasCompactSupport ρ) (hf : HasCompactSupport ⇑f) (t : ℝ) :
    tsupport (average ρ f t) ⊆ move t '' (tsupport ⇑f ×ˢ tsupport ρ) := by
  refine closure_minimal ?_ ((hf.isCompact.prod hc.isCompact).image
    (show Continuous (move t) by unfold move; fun_prop)).isClosed
  intro x hx
  by_contra hh
  apply hx
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
  by_contra hn
  exact hh ⟨(x - (t*y) • time, y), ⟨subset_tsupport ⇑f (right_ne_zero_of_mul hn),
    subset_tsupport ρ (left_ne_zero_of_mul hn)⟩, sub_add_cancel _ _⟩

theorem compact (hc : HasCompactSupport ρ) (hf : HasCompactSupport ⇑f) (t : ℝ) :
    HasCompactSupport (average ρ f t) :=
  ((hf.isCompact.prod hc.isCompact).image
    (show Continuous (move t) by unfold move; fun_prop)).of_isClosed_subset
    (isClosed_tsupport _) (support hc hf t)

theorem smooth (hc : HasCompactSupport ρ) (hs : ContDiff ℝ ∞ ρ) (f : RealTest) :
    ContDiff ℝ ∞ (fun p : ℝ × Point 2 => average ρ f p.1 p.2) := by
  let F := fun (p : ℝ × Point 2) (y : ℝ) => ρ y * f (p.2 - (p.1*y) • time)
  have hd : ContDiff ℝ ∞ F.uncurry :=
    (hs.comp contDiff_snd).mul (f.smooth'.comp (show ContDiff ℝ ∞
      (fun z : (ℝ × Point 2) × ℝ => z.1.2 - (z.1.1 * z.2) • time) by fun_prop))
  have he : (fun p : ℝ × Point 2 => average ρ f p.1 p.2) =
      fun p => ∫ y in tsupport ρ, F p y := by
    funext p
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun _ hy => mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hy) _)).symm
  rw [he]
  exact ContDiff.parametric_integral (f := F) hc.isCompact (Set.Subset.refl _)
    hc.isCompact.measure_lt_top.ne hd

theorem tests (hc : HasCompactSupport ρ) (hs : ContDiff ℝ ∞ ρ) (hm : ∫ y, ρ y = 1)
    (ho : IsOpen D) : Entire.Tests (family ρ) D := by
  intro f hf
  let T (t : ℝ) : RealTest := (compact hc hf.1 (Real.sin t)).toSchwartzMap
    ((smooth hc hs f).comp (contDiff_const.prodMk contDiff_id))
  have h₀ : T 0 = f := by
    refine SchwartzMap.ext fun x => ?_
    change average ρ f (Real.sin 0) x = _
    simp only [average, Real.sin_zero, zero_mul, zero_smul, sub_zero, integral_mul_const, hm, one_mul]
  let K := tsupport ⇑f ×ˢ tsupport ρ
  have hK : IsCompact K := hf.1.isCompact.prod hc.isCompact
  let A := fun z : ℝ × Point 2 × ℝ => move z.1 z.2
  have hA : Continuous A := by unfold A move; fun_prop
  have hL := ((isCompact_Icc (a := (-1:ℝ)) (b := 1)).prod hK).image hA
  have hsub (t) : tsupport ⇑(T t) ⊆ A '' (Set.Icc (-1:ℝ) 1 ×ˢ K) := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := support hc hf.1 (Real.sin t) hx
    exact ⟨(Real.sin t,z), ⟨⟨Real.neg_one_le_sin t, Real.sin_le_one t⟩, hz⟩, rfl⟩

  have hT : ContDiff ℝ ∞ (fun p : ℝ × Point 2 => T p.1 p.2) :=
    (smooth hc hs f).comp (show ContDiff ℝ ∞ (fun p : ℝ × Point 2 => (Real.sin p.1,p.2))
      by fun_prop)
  have ht : Tendsto T (𝓝[>] 0) (𝓝 f) := by
    rw [← h₀]
    exact (ConformalFieldTheory.Ward.continuousAt_family hT hL hsub).continuousWithinAt
  have ha : ∀ᶠ t in 𝓝 (0:ℝ), ∀ z ∈ K, move (Real.sin t) z ∈ D := by
    refine hK.eventually_forall_of_forall_eventually fun z hz => ?_
    have hh : Continuous (fun q : ℝ × Point 2 × ℝ => move (Real.sin q.1) q.2) := by
      unfold move
      fun_prop
    exact (hh.tendsto (0,z)).eventually (ho.mem_nhds
      (by simpa only [move, Real.sin_zero, zero_mul, zero_smul, add_zero] using hf.2 hz.1))
  apply mem_closure_of_tendsto ht
  filter_upwards [ha.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
    (show ∀ᶠ t : ℝ in 𝓝[>] 0, t < Real.pi from
      nhdsWithin_le_nhds (gt_mem_nhds Real.pi_pos))] with t ha ht ht'
  refine ⟨⟨f, hf.1, Real.sin t, Real.sin_pos_of_pos_of_lt_pi ht ht', rfl⟩,
    compact hc hf.1 _, ?_⟩
  intro x hx
  obtain ⟨z,hz,rfl⟩ := support hc hf.1 (Real.sin t) hx
  exact ha z hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Smear
end
