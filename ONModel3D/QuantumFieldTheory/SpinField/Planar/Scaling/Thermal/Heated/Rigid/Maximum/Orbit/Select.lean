module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Orbit.Definition

/-! A single primary maximum controls the selected center and all its coordinate reflections. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row)
open NonGaussian (betaChi)
open NonGaussian.Bridge.Arm (readCharge)
open Length.Weak (level level_pos level_sq)
open Heat (cosine)
open Truncate (Strong high high_nonneg)
open Truncate.IR (response shiftedRead)
open scoped Topology

variable {β C B N D δ ε : ℝ} {μ : Collision.State} {a b x y z : Site}
    {R r T n J k : ℕ} {l : Observable → ℝ}

open Rigid.Local (Flip)
open Rigid.Local.Flip (act act_sub act_join act_box norm_act zero zero_act)

theorem select_orbit (hn : 0 < n) (hk : 0 < k) (hC : 0 < C)
    (ha : ∀ g : Flip, Available β μ (act g a) (act g b) n T C) (hu : k*n ≤ T)
    (hd : D ≤ strength β (outer μ (dipole a b)) (k*n))
    (hs : (2*(J:ℝ))^(95/32:ℝ) * C < ((T:ℝ)/(k*n:ℕ))^(95/32:ℝ) * D) :
    ∃ (g : Flip) (z : Site) (R : ℕ) (N : ℝ), z ∈ box T ∧ R ≤ T ∧
      D / (k:ℝ)^(95/32:ℝ) ≤ N ∧ Peak β μ (act g a-z) (act g b-z) n J R N ∧
      Reflected β μ (act g a-z) (act g b-z) n J R N ∧
      ∀ x ∈ box (J*R), z+x ∈ box T := by
  let F := orbit β μ a b
  have hl := Nat.le_mul_of_pos_left n hk
  obtain ⟨z,R,h⟩ := best F (hl.trans hu)
  obtain ⟨g,hg⟩ := orbit_at β μ a b z R
  have h₀ : D ≤ F 0 (k*n) := by
    refine le_trans ?_ (local_le zero)
    simpa only [localStrength,zero_act,sub_zero] using hd
  have hs' := hs.trans_le ((mul_le_mul_of_nonneg_left h₀
    (Real.rpow_nonneg (by positivity) (95/32:ℝ))).trans (h.origin hl hu))
  have hR := hn.trans_le h.low
  have hs₀ : 0 < score F T z R := lt_of_le_of_lt (by positivity) hs'
  have hN : 0 < F z R := pos_of_mul_pos_right hs₀
    (Real.rpow_nonneg (div_nonneg h.nonneg (Nat.cast_nonneg R)) _)
  have hc : F z R ≤ C := hg.trans_le (strength_le hC.le
    ((ha g).price z h.center R h.low h.high))
  have hm := h.room hR hC.le hc hs'
  have hlow := (div_le_div_of_nonneg_right h₀ (by positivity : 0 ≤ (k:ℝ)^(95/32:ℝ))).trans
    (h.lower hn hN.le hk hl hu le_rfl)
  have ht := ha g
  refine ⟨g,z,R,F z R,h.center,h.high,hlow,⟨ht.row,?_,h.low,hN,
    (ht.reader z h.center).resize (Best.inside hm),?_,?_⟩,reflected hn hC.le ha h hN.le hm g,
    fun _ hx => (Best.nearby hm hx).1⟩
  · rw [Truncate.IR.read_shift ht.row]
    exact ht.pos
  · change ¬ Strong _ _ _ _ (orbit β μ a b z R / 2)
    rw [hg]
    exact strength_sharp (hN.trans_eq hg)
  intro x hx s h₁ h₂
  have he (u : Site) : u-z-x = u-(z+x) := by abel
  rw [he,he]
  have hv := ht.price _ (Best.nearby hm hx).1 s h₁ (h₂.trans (Best.inside hm))
  exact (strength_attained hC.le hv).2.weaken
    ((local_le g).trans (h.slope hm hn hN.le hx h₁ h₂))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum
