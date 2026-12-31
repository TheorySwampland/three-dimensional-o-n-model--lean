module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Optical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Revision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Combine the common field envelope with optical motion on the central chart. The same test constant is used for the segment and the spherical field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource Edge)
open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.Foundation (Point)
open Stress.Fixed (Observable)
open Cloud (Route time leg)
open scoped Topology
open Cloud (compactPair)
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (cut_zero cut_one cut_mem)
open Equator.Quiet.Profile.Primitive (Control)
open QFTInfra.Foundation (radius)
open Stress.Geometry (radius_pos)
open Motion (LengthPair)
open Expansion (affine)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ}
    {F : ℕ → Frame} {a r x l : ℕ → ℝ} {φ : ℝ → ℝ} {H C : ℝ}

    {f g ω : Point 2 → ℝ} {y : Point 2} {M s d b σ R K J : ℝ}
    {N m : ℕ} {z : ℕ → Site}
variable {D V U v t B L ε : ℝ} {j : Site} {n : ℕ} {c : Control} {S : Frame.Shell ν ceiling c}
variable {k p q : ℕ} {η T : ℝ} {P : LengthPair}

def Charts (d H : ℝ) :=
  ∀ L ≥ (1:ℝ), ∀ y : Point 2, radius y ≤ 2*L →
    Check (density d L 0) (logSize L 0) H y

theorem Test.raise (a : Test f ω H y) (hh : H ≤ J) : Test f ω J y :=
  ⟨a.whole,a.bounded,a.smooth,a.continuous,a.size.trans hh,a.length.trans hh,
    fun z hz p hp => (a.varies z hz p hp).trans
      (mul_le_mul_of_nonneg_right hh dist_nonneg)⟩

theorem charts (hd : d ∈ Icc 2 3) (h : Paths d D H n k) (hH : 200 ≤ H) :
    ∃ J ≥ (200:ℝ), Charts d J ∧ Paths d D J n k := by
  obtain ⟨M,_,ht⟩ := tests hd
  refine ⟨max H M,hH.trans (le_max_left ..),?_,?_⟩
  · intro L hL y hy
    have hh : radius (0:Point 2) = 0 := by simp [radius]
    have hm := ht L hL 0 (by rw [hh]; norm_num)
    exact ⟨(hm 0 (by rw [hh]; positivity)).raise (le_max_right ..),
      (hm _ hy).raise (le_max_right ..)⟩
  filter_upwards [h] with R hR
  obtain ⟨f,hf⟩ := hR
  refine ⟨f,fun L hL y hy => ?_⟩
  obtain ⟨g,t,ht',a,hb⟩ := hf L hL y hy
  refine ⟨g,t,ht',⟨a.base,a.direction,a.localize,?_,a.positive⟩,hb⟩
  intro w hw
  exact ⟨(a.test w hw).left.raise (le_max_left ..),(a.test w hw).right.raise (le_max_left ..)⟩

def Central (P : LengthPair) (d U η B : ℝ) :=
  ∀ T > (0:ℝ), 1 ≤ T^(1/d) → ∀ y ≠ 0, radius y ≤ T^(1/d) →
    |scaled P d T y - vacuum U y| ≤ B*shape η (radius y)

variable {A : Mixed.Table u ν (time F) (Reference.reading F a)}

theorem central (hc : Dilates (Optics.result A φ d))
    (ht : Charts d H) (ha : Contact (F := F) (a := a) A φ U H η B) :
    Central (Optics.result A φ d) d U η B := by
  intro T hT hL y hy hr
  rw [inner hc hT d hy]
  have hi := ht _ hL _ (hr.trans (show T^(1/d) ≤ 2*T^(1/d) by linarith only [hL]))
  exact ha hi hy (fun p hp => (log_local hL (by simp [radius] : radius (0 : Point 2) ≤ 2)
    (by linarith only [hL,hp] : ‖p‖ ≤ 5*T^(1/d))).trans hi.left.size)

theorem Path.diff (ha : Contact (F := F) (a := a) A φ U H η B)
    (h : Path f g H D n y) (hy : y ≠ 0) (ht : |t| ≤ 1/2) :
    |compactPair A φ (affine f g (t/2)) 0 0 y - compactPair A φ f 0 0 y| ≤
      2*B*shape η (radius y) := by
  have h₀ := h.test 0 (by norm_num)
  simp only [affine,zero_smul,add_zero] at h₀
  exact ha.diff (h.test _ (Expansion.half_mem ht)) h₀ hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong
end
