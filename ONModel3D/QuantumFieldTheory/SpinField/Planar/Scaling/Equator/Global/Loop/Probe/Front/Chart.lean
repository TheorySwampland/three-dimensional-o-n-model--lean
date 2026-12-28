module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Front.Time
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Parametrize only the forward half of the moving boundary.
The entry radius recovers the first coordinate, and the height then
recovers the normal angle uniquely. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Front

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot.Step.Apron (tube' W window_tube' window_W)

variable {L s t : ℝ} {z : ℂ}

def domain (s t : ℝ) := Ioo s t ×ˢ Ioo 0 π

def face (s t : ℝ) := Function.uncurry point '' domain s t

theorem continuous_point : Continuous (Function.uncurry point) := by
  have he : Function.uncurry point = fun p : ℝ × ℝ =>
      ((p.1*sin p.2:ℝ):ℂ) + ((p.1*(cos p.2-1):ℝ):ℂ)*Complex.I := by
    funext p
    apply Complex.ext <;> simp only [Function.uncurry,point,Complex.add_re,Complex.add_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.mul_I_re,Complex.mul_I_im,
      neg_zero,zero_add,add_zero]
  rw [he]
  fun_prop

theorem injective (hs : 0 < s) (t : ℝ) :
    InjOn (Function.uncurry point) (domain s t) := by
  rintro ⟨r,φ⟩ ⟨hr,hφ⟩ ⟨u,ψ⟩ ⟨hu,hψ⟩ he
  change point r φ = point u ψ at he
  have hr' : 0 < r := hs.trans hr.1
  have hu' : 0 < u := hs.trans hu.1
  have hh := congrArg (time 0) he
  rw [time_point le_rfl hr' hφ,time_point le_rfl hu' hψ] at hh
  subst u
  have hi : r*(cos φ-1) = r*(cos ψ-1) := congrArg Complex.im he
  have hc : cos φ = cos ψ := by linarith only [mul_left_cancel₀ hr'.ne' hi]
  exact Prod.ext rfl (strictAntiOn_cos.injOn (Ioo_subset_Icc_self hφ)
    (Ioo_subset_Icc_self hψ) hc)

theorem face_spec (hL : 0 ≤ L) (hs : 0 < s) (hz : z ∈ face s t) :
    0 < z.re ∧ z.im < 0 ∧ time L z ∈ Ioo s t := by
  obtain ⟨⟨r,φ⟩,⟨hr,hφ⟩,rfl⟩ := hz
  have hp : 0 < r := hs.trans hr.1
  exact ⟨point_re hp hφ,point_im hp hφ,by
    change time L (point r φ) ∈ Ioo s t
    rwa [time_point hL hp hφ]⟩

theorem face_subset (hL : 0 ≤ L) (hs : 0 < s) (t : ℝ) :
    face s t ⊆ tube' t L \ tube' s L := by
  intro z hz
  obtain ⟨_,hy,hu,hv⟩ := face_spec hL hs hz
  rw [Set.mem_sdiff,time_lt (hs.trans (hu.trans hv)),time_lt hs]
  exact ⟨⟨hy,hv⟩,fun h => hu.not_ge h.2.le⟩

theorem window_face (hs : 0 < s) (t : ℝ) : Sweep.Window (face s t) :=
  ⟨(measurableSet_Ioo.prod measurableSet_Ioo).image_of_continuousOn_injOn
    continuous_point.continuousOn (injective hs t),
    (window_tube' t 0).bounded.subset ((face_subset le_rfl hs t).trans sdiff_subset)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Front
end
