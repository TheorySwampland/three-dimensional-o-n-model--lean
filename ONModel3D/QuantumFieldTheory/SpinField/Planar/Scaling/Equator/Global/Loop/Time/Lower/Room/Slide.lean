module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Room.Far
public import UniqueCFT.Entropy.Isolated.Buffered
public import UniqueCFT.Conformal.WordVacuum
import Mathlib.Tactic.Linarith

/-! Remove the collars by shifting the positive reading only, then exhaust the open test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Room

open Set Real Filter
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact (test)
open Arm.Slot.Step.Jump
open StatisticalMechanics
open NonGaussian (betaChi)
open scoped Pointwise

open MeasureTheory Metric PulseWord.Algebra
open UniqueCFT.Geometry.Pulse (above rectangle open_rectangle bounded_rectangle)
open UniqueCFT.Geometry.Wedge (Net)
open UniqueCFT.Entropy.Pulse (planeNet)
open Isolated (ExteriorFinite)
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {N : Net H} {M : Set ℂ → VonNeumannAlgebra H}
  {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Filter Light.Index} [V.NeBot]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {W D w h K : ℝ} {X Y B C : Set ℂ}

open Isolated
open UniqueCFT.Geometry.Pulse (closure_rectangle open_above)

variable {W' D' : ℝ}

theorem open_nonempty (hw : 0 < W) (hd : 0 < D) :
    (rectangle (-W) W D).Nonempty :=
  ⟨⟨0,D/2⟩,⟨neg_lt_zero.mpr hw,hw⟩,⟨half_pos hd,half_lt_self hd⟩⟩

theorem nested (hw : w ≤ W) (hd : h ≤ D) :
    rectangle (-w) w h ⊆ rectangle (-W) W D :=
  fun _ hz => ⟨⟨(neg_le_neg hw).trans_lt hz.1.1, hz.1.2.trans_le hw⟩,
    hz.2.1,hz.2.2.trans_le hd⟩

theorem slide (hW : 0 < W) (hD : 0 < D) (hW' : W < W') {s : ℝ}
    (hs : 0 < s) (hs' : s < D'-D) :
    closure (rectangle (-W) W D) ⊆ down s (rectangle (-W') W' D') := by
  rw [closure_rectangle (neg_lt_self hW) hD]
  intro z hz
  change z + (s:ℂ)*Complex.I ∈ rectangle (-W') W' D'
  simp only [rectangle,mem_ofPred_eq,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
    Complex.I_re,mul_zero,Complex.ofReal_im,Complex.I_im,sub_zero,add_zero,
    Complex.add_im,Complex.mul_im,mul_one]
  exact ⟨⟨(neg_lt_neg hW').trans_le hz.1.1, hz.1.2.trans_lt hW'⟩,
    add_pos_of_nonneg_of_pos hz.2.1 hs, by linarith only [hz.2.2,hs']⟩

theorem charge [TopologicalSpace.SeparableSpace H] (hν : IsFreeBoundaryState betaChi ν)
    (ht : Tendsto t U atTop) (hV : V ≤ Light.mesh U) (hΩ : ‖Ω‖ = 1)
    (hm : PlanarLocal (planeNet N)) (hr : PlanarRigid Ω (planeNet N))
    (hc : CircleCover (planeNet N) 1) (ho : Notch.Outer (planeNet N))
    (hp : Pairs Ω (planeNet N) t V) (he : Enlargement Ω (planeNet N) t V)
    (hw : w ≤ W) (hh : h ≤ D) (hW : 0 < W) (hD : 0 < D)
    (hW' : W < W') (hD' : D < D')
    (hk : ∀ᶠ r : ℝ in atTop,
      Flat.one (Plane.entropy ν) (r*W) (r*D) (r*w) (r*h) ≤ K) :
    chargeAt Ω (planeNet N (above 0)).commutant (planeNet N (rectangle (-W') W' D')).commutant
      (planeNet N (rectangle (-w) w h)) ≤ ENNReal.ofReal K := by
  have hf := hp.exterior hV ht hΩ hm ho
  have h₁ := open_nonempty (hW.trans hW') (hD.trans hD')
  have hb := bounded_rectangle (-w) w h
  refine charge_of_nested (vacuum hΩ) hm hc hf (planeNet_openLimit _)
    (open_rectangle _ _ _) hb (open_rectangle _ _ _) h₁
    (nested (hw.trans hW'.le) (hh.trans hD'.le)) (fun _ hz => hz.2.1)
    (open_above 0) ?_
  intro X Y C hx hy hC hn hxy hye hj hca
  have hys := (subset_closure.trans hye)
  have hy' := hb.subset hys
  have hx' := hy'.subset (subset_closure.trans hxy)
  obtain ⟨δ,hδ,ht'⟩ := down_inside hy hx' hxy
  obtain ⟨s,hs,hs'⟩ := exists_between (lt_min hδ (sub_pos.mpr hD'))
  have hsi := ht' s hs (lt_min_iff.mp hs').1

  let P := rectangle (-W) W D
  let P' := rectangle (-W') W' D'
  let Z := down s X
  have hz := down_open s hx
  have hz' := hy'.subset (subset_closure.trans hsi)
  have hsub : Y ⊆ P := hys.trans (nested hw hh)
  have h₀ : IsOpen P := open_rectangle _ _ _
  have hout := ho (bounded_rectangle (-W) W D) (down_open s (open_rectangle _ _ _))
    (down_nonempty s h₁) (slide hW hD hW' hs (lt_min_iff.mp hs').2)
  have hle : (planeNet N (down s P')).commutant ≤ planeNet N (closure P)ᶜ :=
    (anti hout).trans_eq (VonNeumannAlgebra.commutant_commutant _)
  have hse : Disjoint (closure Z) (closure (closure P)ᶜ) :=
    disjoint_compl_right.mono (hsi.trans hsub)
      (closure_minimal (compl_subset_compl.mpr subset_closure) h₀.isClosed_compl)
  have hi := hp.unbounded hV ht hΩ hm hz ⟨hz.measurableSet,hz'⟩ isClosed_closure.isOpen_compl hse
  have hi' : Z ⊆ Flat.bar w h := by
    intro z hZ
    have hz'' := hys (hsi (subset_closure hZ))
    exact ⟨abs_lt.mpr hz''.1,hz''.2.1.le,hz''.2.2⟩
  rw [← down_info hΩ hr hx hx' (open_rectangle _ _ _) (bounded_rectangle _ _ _) s]
  exact (sub_le_sub (hi.mutual_mono hΩ hle) le_rfl).trans
    (far hν ht hV hΩ hm hp he hw hh hW hD hk hz ⟨hz.measurableSet,hz'⟩ hy
      ⟨hy.measurableSet,hy'⟩ hi' hsi hsub hj hca (hf Y C hy hy' hC hn hj))

end Room

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
