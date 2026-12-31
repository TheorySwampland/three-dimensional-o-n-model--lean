module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Weak.Change
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transfer the linear gain to the continuum at fixed optical length. The bound applies uniformly at arbitrary nonzero separations in the compact chart. -/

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

theorem increment_bound (h : Route u F ν a r x l C φ)
    (hω : Continuous ω) (hH : |ω y| ≤ H)
    (hz : Tendsto (fun i => (F i).position (z i)) u (𝓝 y)) :
    ∀ᶠ i in u, |Reference.increment (F i) (a i) (ω ((F i).position (z i)))| ≤
      H * |Reference.shiftValue φ 1| + 1 := by
  have hv := increment h.calibration ((hω.tendsto _).comp hz)
  refine hv.abs.eventually_le_const ?_
  rw [abs_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hH (abs_nonneg _)) (lt_add_one _)

theorem real (h : Route u F ν a r x l C φ)
    (A : Mixed.Table u ν (time F) (Reference.reading F a))
    (S : Frame.Shell ν ceiling c) (hH : 200 ≤ H)
    (hM : 1 ≤ M) (he : Bills u F a l H M S.σ) :
    ∃ B > (0:ℝ), ∀ T ∈ Icc (0:ℝ) 1, ∀ {f ω : Point 2 → ℝ} {y : Point 2},
      Check f ω H y → y ≠ 0 → (∀ z, f z ≤ T*ceiling) →
      |compactPair A φ f 0 0 y - compactPair A φ f ω 0 y| ≤ B*T/radius y^8
        + B*T := by
  let D := H*|Reference.shiftValue φ 1| + 1
  let E := D*ceiling*S.P.magnetic
  let L := S.D*E*M+S.D*(E+M)*E
  have hh : 0 < H := by linarith only [hH]
  have hD : 0 < D := by unfold D; positivity
  have hE : 0 < E := mul_pos (mul_pos hD (exp_pos _)) S.P.magnetic_pos
  have hL : 0 < L := by have hh' := S.separate.pos; unfold L; positivity
  let B := L*(2*M)^8
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B,hB,?_⟩
  intro T hT f ω y t hy hf
  let z i := Lattice.siteAt (F i) y
  have hz : Tendsto (fun i => (F i).position (z i)) u (𝓝 y) :=
    Lattice.position_limit (F := F) h.setup.top tendsto_const_nhds
  let s := min 1 ‖y‖
  have hs : s ∈ Ioc (0:ℝ) 1 := ⟨lt_min one_pos (norm_pos_iff.mpr hy),min_le_left ..⟩
  obtain ⟨b,hb,hu,hm,_,_,_,ht⟩ := accounts h he hs (min_le_right ..) hz
  have hp := pairings h S.separate hb
  have h₀ : Tendsto (fun i => (F i).position 0) u (𝓝 0) := by simp [Frame.position_zero]
  have hw₀ := increment_bound h t.left.continuous t.left.length (z := 0) h₀
  have hw₁ := increment_bound h t.left.continuous t.right.length hz
  have hl := hu.trans hs.2
  refine le_of_tendsto ((t.zero.limit h A hz hy).sub (t.limit h A hz hy)).abs ?_
  filter_upwards [ht t.zero,h.setup.prepare h.fine S.P hb (by linarith only [hl]),
    hp,hw₀,hw₁] with i hi hi' hj hk₀ hk₁
  have h₁ (p : Site) : Optics.window f i ((F i).position p) ≤ T*ceiling :=
    (mul_le_of_le_one_right (t.left.bounded _).1 (cut_mem _ _).2).trans (hf _)
  have h₂ : ∀ p ∈ ({0,z i} : Finset Site),
      |Reference.increment (F i) (a i) (ω ((F i).position p))| ≤ D := by
    intro p ph
    simp only [Finset.mem_insert,Finset.mem_singleton] at ph
    rcases ph with rfl|rfl
    · exact hk₀
    exact hk₁
  have h₃ := cost hi' ⟨hb,by linarith only [hl]⟩ hT hi h₁ h₂
    (hj hi.source hi.lower) S.separate.pos
  refine h₃.trans ?_
  have ht' := hT.1
  have hr := radius_pos hy
  have h₄ : L*T/b^8 ≤ B*T/(2*s)^8 := by
    rw [div_le_div_iff₀ (by positivity) (by have := hs.1; positivity)]
    unfold B
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by have := hs.1; positivity)
      (show 2*s ≤ 2*M*b by linarith only [hm]) 8) (by positivity : 0 ≤ L*T)).trans_eq (by ring)
  refine h₄.trans ?_
  rcases le_total 1 ‖y‖ with h'|h'
  · rw [show s = 1 from min_eq_left h']
    exact le_add_of_nonneg_of_le (by positivity) (div_le_self (by positivity) (by norm_num))
  rw [show s = ‖y‖ from min_eq_right h']
  exact le_add_of_le_of_nonneg (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ hr.le (Collision.Ring.radius_le_two_norm _) _)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong.Weak
end
