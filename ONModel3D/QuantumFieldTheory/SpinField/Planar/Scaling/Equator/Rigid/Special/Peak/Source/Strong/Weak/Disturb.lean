module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Weak.Blend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Apply the three bounded length tests to recover the exact logarithmic shift. The error vanishes uniformly against one contact envelope. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong.Weak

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
open Motion (unitField roundLog)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ}
    {F : ℕ → Frame} {a r x l : ℕ → ℝ} {φ : ℝ → ℝ} {H C : ℝ}

    {f g ω : Point 2 → ℝ} {y : Point 2} {M s d b σ R K J : ℝ}
    {N m : ℕ} {z : ℕ → Site}
variable {D V U v t B L ε : ℝ} {j : Site} {n : ℕ} {c : Control} {S : Frame.Shell ν ceiling c}
variable {k p q : ℕ} {η T : ℝ} {P : LengthPair}
variable {w : Point 2 → ℝ}

theorem recover {Y : ℝ → ℝ} {Z : ℝ}
    (h : Y s-Y 0 = (s^2+s)/2*(Y 1-Y 0) + (s^2-s)/2*(Y (-1)-Y 0))
    (hy : ∀ v : ℝ, |v| ≤ 1 → |Z-Y v| ≤ B) :
    |Y s-Y 0| ≤ 2*B*(|s|^2+|s|) := by
  have he (v) (hv : |v| ≤ 1) : |Y v-Y 0| ≤ 2*B := by
    refine (abs_sub_le _ Z _).trans ?_
    rw [abs_sub_comm (Y v)]
    linarith only [hy v hv,hy 0 (by norm_num)]
  have hb := (abs_nonneg _).trans (hy 0 (by norm_num))
  have hp := abs_add_le (s^2) s
  have hn := abs_sub (s^2) s
  rw [abs_pow] at hp hn
  rw [h]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (add_le_add
    (mul_le_mul (div_le_div_of_nonneg_right hp (by norm_num)) (he 1 abs_one.le)
      (abs_nonneg _) (by positivity))
    (mul_le_mul (div_le_div_of_nonneg_right hn (by norm_num)) (he (-1) (by norm_num))
      (abs_nonneg _) (by positivity))).trans_eq (by ring)

def observed (A : Mixed.Table u ν (time F) (Reference.reading F a)) (φ : ℝ → ℝ)
    (d T : ℝ) (p y : Point 2) (s : ℝ) :=
  compactPair A φ (T • density d 1 p) (offset (logSize 1 p) s) 0 y

theorem disturbance (h : Route u F ν a r x l C φ)
    (A : Mixed.Table u ν (time F) (Reference.reading F a))
    (hd : d ∈ Icc 2 3) (hd' : Deformation.Drift φ)
    (S : Frame.Shell ν ceiling c) (hJ : 0 < J) (hh : Near.Bound S 1 J U A φ) :
    ∃ K B : ℝ, 0 < K ∧ 1 ≤ B ∧
    ∀ T ∈ Ioc (0:ℝ) 1, ∀ p : Point 2, radius p ≤ 2 →
    ∀ y ≠ 0, radius y ≤ 2 →
    let Y := observed A φ d T p y
    |Y 0-vacuum U y| ≤ B*shape S.η (radius y) ∧
    |Y (-(log T/d))-Y 0| ≤ K*loss d S.η T*shape (S.η/2) (radius y) := by
  obtain ⟨H,hH⟩ := family hd
  have hH' : 200 ≤ H := by linarith only [hH.size]
  obtain ⟨M,hM,he⟩ := bills h hd' S (by linarith only [hH'] : 0 ≤ H)
  obtain ⟨B,hB,hc⟩ := contact h A hM he hJ hh hH'
  obtain ⟨L,hL,hl⟩ := real h A S hH' hM he
  refine ⟨2*(2*B+2*L),B,by positivity,hB,?_⟩
  intro T hT p hp y hy hz Y
  let f := T • density d 1 p
  let Z := compactPair A φ f 0 0 y
  have ht := hH.test p hp y hz T ⟨hT.1.le,hT.2⟩
  have ha (s) (hs : |s| ≤ 1) : |Y s-vacuum U y| ≤ B*shape S.η (radius y) :=
    hc (ht s hs) hy (fun z h => hH.bound p hp z h s hs)
  have h₀ : |Z-vacuum U y| ≤ B*shape S.η (radius y) :=
    hc (ht 0 (by norm_num)).zero hy (fun _ _ => by simp; linarith only [hH'])
  refine ⟨ha 0 (by norm_num),?_⟩
  have hi (s) (hs : |s| ≤ 1) :
      |Z-Y s| ≤ (2*B+2*L)*T^(S.η/16)*shape (S.η/2) (radius y) := by
    refine blend ⟨S.small.1,by linarith only [S.small.2]⟩ hB hL hT (radius_pos hy) ?_
      (hl T ⟨hT.1.le,hT.2⟩ (ht s hs) hy (amplify hd hp hT.1.le))
    refine (abs_sub_le _ (vacuum U y) _).trans ?_
    rw [abs_sub_comm (vacuum U y)]
    exact (add_le_add h₀ (ha s hs)).trans_eq (by ring)
  have ht₀ : Test f (logSize 1 p) H 0 := by
    have ht' := (ht 0 (by norm_num)).left
    rwa [show offset (logSize 1 p) 0 = logSize 1 p by funext x; simp [offset]] at ht'
  refine (recover (Y := Y) (polynomial h A ht₀ hy (-(log T/d))) hi).trans_eq ?_
  unfold loss
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong.Weak
end
