module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Fee
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Sweep
import Mathlib.Tactic.Linarith

/-! Averaging over the two curvatures turns the central strip into
a small multiple of the full motion between the two tangent pairs
in the fixed disk. No choice of the moving frame is integrated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc.Frame

open Set MeasureTheory
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {f : Frame} {w t d l T : ℝ} {p : ℝ × ℝ}

local notation "𝓜" => planeNet G.net

def full (f : Frame) (x : H) (M : Set ℂ → VonNeumannAlgebra H) (p : ℝ × ℝ) (w l : ℝ) :=
  chargeAt x (M (f.chamber p w 0)) (M (f.chamber p w l)) (M (f.disk w)).commutant

theorem moved_visible (hf : 0 ≤ f.base 0) (hp : p ∈ launch) (hw : w ∈ small)
    (ht : t ∈ small) : -(3/4:ℝ) ≤ (f.moved hp hw ht).base 0 := by
  have h := (abs_le.mp ((component _ 0).trans (f.contact_bound hp hw ht))).1
  change -(15*t*w) ≤ (f.moved hp hw ht).base 0 - f.base 0 at h
  linarith only [hf,h,mul_le_mul ht.2 hw.2 hw.1 (by norm_num)]

theorem fee_increment (hM : Seamless 𝓜) (hr : Corner.Rotations G ξ) (v : Vacuum (ξ T))
    (hf : 0 ≤ f.base 0) (hp : p ∈ launch) (hw : w ∈ small) (hw' : 0 < w)
    (ht : t ∈ small) (hu : t+d ∈ small) (hd : 0 < d)
    (hy : Approximable (𝓜 (f.disk w)).commutant) :
    f.fee (ξ T) 𝓜 (pair w (t+d/2) p) w (width w d) ≤
      chargeAt (ξ T) (𝓜 (f.chamber p w t)) (𝓜 (f.chamber p w (t+d)))
        (𝓜 (f.disk w)).commutant := by
  have hm : t+d/2 ∈ small := ⟨by linarith only [ht.1,hd],by linarith only [hu.2,hd]⟩
  let g := f.moved hp hw hm
  have hg : -(3/4:ℝ) ≤ g.base 0 := moved_visible hf hp hw hm
  obtain ⟨m⟩ := move hr ((by norm_num : -(3/4:ℝ) ≤ 0).trans hf) hg rfl
  have hw₂ : 2*w ≤ 1/100 := by linarith only [hw.2]
  rw [m.fee v.unit (m.source T) hw₂]
  refine enclosed v hM (g.lower_open _ _ _) (g.upper_open _ _ _)
    ((g.disk_bounded hg hw₂).subset inter_subset_left) (f.disk_open _)
    (g.lower_rim hM hr _ _ _) (f.disk_rim hM hr _) hy (g.lower_upper _ _ _) inter_subset_left
    (f.shifted_disk hp hw hm)
    (subset_inter (f.before hp hw ht hm (by linarith only [hd]) (by linarith only)) inter_subset_left)
    (f.after hp hw hm hu (by linarith only [hd]) (by linarith only)) inter_subset_left ?_
  intro z hz
  have h := f.central hp hw hm (z := z) (le_of_lt (g.added_central _ _ _ hz))
  exact lt_of_le_of_lt h (half_lt_self hw')

theorem disk_nonempty (hf : f.base = north) (hw : 0 < w) : (f.disk w).Nonempty := by
  have he : stereo 0 = north := by
    apply space_ext <;> norm_num [stereo_zero,stereo_one,stereo_two,north,triple_zero,
      triple_one,triple_two]
  refine ⟨0,?_⟩
  change ‖stereo 0 - f.base‖ < w
  rwa [he,hf,sub_self,norm_zero]

theorem external_bound [TopologicalSpace.SeparableSpace H] (hM : Seamless 𝓜)
    (hC : Corner.Circles G) (hΩ : ‖G.vacuum‖ = 1) (hr : Corner.Rotations G ξ)
    (v : Vacuum (ξ T)) (hf : f.base = north) (hl : Duration l) (hw : w ∈ small)
    (hw' : 0 < w) (hd : d ∈ Ioc 0 (l/2)) :
    (∫⁻ p in core, f.fee (ξ T) 𝓜 p w (width w d)) ≤ ENNReal.ofReal (2*d/l) *
      ((2:ℝ≥0∞)^2 * ∫⁻ p in launch, f.full (ξ T) 𝓜 p w l) := by
  have hf' : 0 ≤ f.base 0 := by rw [hf]; exact zero_le_one
  have hy := exterior_matrix hM hC hΩ (f.disk_open w)
    (f.disk_bounded ((by norm_num : -(3/4:ℝ) ≤ 0).trans hf')
      (by linarith only [hw.2])) (disk_nonempty hf hw')
  refine hl.sweep (P := fun p t => 𝓜 (f.chamber p w t))
    (Y := fun _ => (𝓜 (f.disk w)).commutant) v hw hd fun p hp => ?_
  refine ⟨fun _ hs _ ht h => hM.planar.isotone
    (f.chamber_mono hp hw (hl.time hs) (hl.time ht) h),?_,hy,fun t ht => ?_⟩
  · rw [Apart,VonNeumannAlgebra.commutant_commutant]
    exact hM.planar.isotone inter_subset_left
  exact fee_increment hM hr v hf' hp hw hw'
    (hl.time ⟨ht.1,by linarith only [ht.2,hd.1]⟩)
    (hl.time ⟨by linarith only [ht.1,hd.1],by linarith only [ht.2]⟩) hd.1 hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc.Frame
end
