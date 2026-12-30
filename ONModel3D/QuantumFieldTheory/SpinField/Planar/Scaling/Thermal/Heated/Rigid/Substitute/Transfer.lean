module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Substitute.Difference

/-! Replace a scalar test by one bond on another row. Only the
mirrors of the residuals have to agree, to a prescribed accuracy
in the thermal unit of the final wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Substitute

open Critical Filter MeasureTheory NonGaussian
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed
open Dose
open Dose.Scalar (Test meter remove reference)
open Heated.Insertion (Base)
open scoped Topology

variable {ν μ : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {F : Observable} {r n j k : ℕ} {A C ε : ℝ}


open Stress.Fixed.Shell (mirror)
open Heated.Insertion (centered centered_continuous centered_depends)
open Truncate (Strong high high_pow high_nonneg)
open Detect (Row)

variable {G : Observable} {R s : ℕ} {β a B : ℝ}


theorem transfer (b : Base ν S hS p) (he : Budget.Eliminates ν) (hB : 0 < B) :
    ∃ A > (0:ℝ), ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∃ k : ℕ,
      ∀ β μ, Row β μ → ∀ r R : ℕ, k ≤ r → (r:ℝ) ≤ δ*R →
      ∀ F G : Observable, Test ν r F → Scalar.size ν r F ≤ B →
      Continuous G → DependsOn G (box r : Set Site) →
      high β 128 G r ≤ B * Unit.p ν r →
      high β 128 (centered μ 0) r ≤ B * Unit.p ν r →
      (∀ a : ℝ, |a| ≤ A → ∀ s : ℕ, 32*r ≤ s → s ≤ R →
        mirror μ (remove μ a G) s ≤ mirror ν (remove ν a F) s + δ * Unit.p ν R) →
      ∃ a : ℝ, |a| ≤ A ∧ high β 128 (remove μ a G) R ≤ ε * Unit.p ν R := by
  obtain ⟨k₀,L,hL,ht⟩ := critical b he
  let A := L*B
  have hA : 0 < A := mul_pos hL hB
  obtain ⟨M,hM,hm⟩ := critical_mirror b
  obtain ⟨k₁,E,hE,hg⟩ := Ground.high_nested
  obtain ⟨k₂,D,hD,hd⟩ := Ground.high_transfer (by norm_num : (0:ℝ) ≤ 11/4) (by norm_num)
  let V := max (E*(4*(1+A)*B)) (M*A)
  have hV : 0 < V := lt_max_of_lt_right (by positivity)
  refine ⟨A,hA,fun ε hε => ?_⟩
  let e := ε / (2*D)
  have he' : 0 < e := by unfold e; positivity
  obtain ⟨η,hη,hcut⟩ := slack b hV he'
  obtain ⟨K,hK,hk⟩ := ht (η/(M*B)) (by positivity)
  obtain ⟨δ,hδ,hg'⟩ := hcut (K+1) (by omega)
  let d := min δ (min e (1/32))
  have hd' : 0 < d := by unfold d; positivity
  refine ⟨d,hd',max 2 (max k₀ (max k₁ k₂)),?_⟩
  intro β μ hμ r R hr hr' F G hF hF' hG hG' h₁ h₂ hcmp
  have hr₀ : 2 ≤ r := by omega
  have hR : 32*r ≤ R := by
    have h := hr'.trans (mul_le_mul_of_nonneg_right ((min_le_right ..).trans (min_le_right ..))
      (Nat.cast_nonneg _))
    exact_mod_cast (show 32*(r:ℝ) ≤ R by linarith only [h])
  have hR₀ : 0 < R := by omega
  have hcut' := hg' r R (by omega) (hr'.trans
    (mul_le_mul_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg _)))
  obtain ⟨a,ha,hf⟩ := hk r (K*r) (by omega) le_rfl _ hF
  have ha' : |a| ≤ A := ha.trans (mul_le_mul_of_nonneg_left hF' hL.le)
  obtain ⟨hc,hs,hu⟩ := start hA hB ha' hG (by omega) hG' h₁ h₂
  let P := (R:ℝ)^(11/4:ℝ) * Unit.p ν R
  have hP : 0 ≤ P := mul_nonneg (by positivity) (Unit.p_nonneg ..)
  have hstart : ((16*r:ℕ):ℝ)^(11/4:ℝ) * high β 128 (remove μ a G) (16*r) ≤ e*P := by
    refine hcut' _ r le_rfl (by omega) (by omega) _ ?_ ?_
    · refine (hg _ _ hμ _ _ (by omega : k₁ ≤ r) (by omega) _
        (by decide : 0 < 128) _ hc hs).trans ?_
      refine (mul_le_mul_of_nonneg_left hu hE.le).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left ..) (Unit.p_nonneg ..)
    intro hn
    have h := Nat.mul_le_mul_right r (show 2 ≤ K+1 by omega)
    omega
  have hmirror (s : ℕ) (hs₁ : 2*(16*r) ≤ s) (hs₂ : s ≤ R) :
      (s:ℝ)^(11/4:ℝ) * mirror μ (remove μ a G) s ≤ (2*e)*P := by
    let j := s/16
    have hj : r ≤ j := by unfold j; omega
    have ht' := hF.remove hr₀ a
    have hj' : Test ν j (remove ν a F) := ⟨ht'.scalar,
      ht'.support.mono (Finset.coe_subset.mpr (Cut.box_subset (by omega))),ht'.center⟩
    have hm' := hm _ s (by omega) (by unfold j; omega) _ hj'
    have hcost : (s:ℝ)^(11/4:ℝ) * mirror ν (remove ν a F) s ≤ e*P := by
      refine hcut' _ j hj (by unfold j; omega) (by unfold j; omega) _ (hm'.trans ?_) ?_
      · have h₃ := (hf j hj).1.trans (mul_le_mul_of_nonneg_left hF' hL.le)
        exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left h₃ hM.le).trans
          (le_max_right ..)) (Unit.p_nonneg ..)
      intro hk'
      have hkn := (Nat.mul_le_mul_right r (Nat.le_succ K)).trans hk'
      have h₃ := ((hf j hj).2 hkn).trans (mul_le_mul_of_nonneg_left hF' (by positivity))
      exact hm'.trans (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left h₃ hM.le).trans_eq (by field_simp)) (Unit.p_nonneg ..))
    have hcost' : (s:ℝ)^(11/4:ℝ) * (d * Unit.p ν R) ≤ e*P := by
      rw [mul_left_comm]
      refine mul_le_mul ((min_le_right ..).trans (min_le_left ..))
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity)
          (Nat.cast_le.mpr hs₂) (by norm_num)) (Unit.p_nonneg ..)) ?_ he'.le
      exact mul_nonneg (by positivity) (Unit.p_nonneg ..)
    refine (mul_le_mul_of_nonneg_left (hcmp _ ha' s (by omega) hs₂)
      (by positivity : 0 ≤ (s:ℝ)^(11/4:ℝ))).trans ?_
    rw [mul_add]
    exact (add_le_add hcost hcost').trans_eq (by ring)
  refine ⟨a,ha',?_⟩
  have hu' := hd _ _ hμ (16*r) R (by omega) (by omega) (by omega) _ hc
    (dependsOn_box_mono (by omega) hs) ((2*e)*P) (by positivity)
    (hstart.trans (by linarith only [mul_nonneg he'.le hP])) hmirror
  refine le_of_mul_le_mul_left (hu'.trans_eq ?_)
    (by positivity : 0 < (R:ℝ)^(11/4:ℝ))
  unfold e P
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Substitute
end
