module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split.Many
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split.Bond

/-! Uniform supply of intermediate sites. On the finitely many
initial scales the original site itself supplies the required volume
fraction. No inner bound on the ordinary susceptibility is called
outside the given temperature window. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split

open StatisticalMechanics PhaseDiagram NonGaussian Bridge
open Collision.Fusion (B)
open Return (Active)
open Ratio.Mark (slope)

variable {C c D K T : ℝ}

theorem neighbor (hC : 1 ≤ C) (hc : 0 < c) (hd : Density D c) (hK : 0 < K) (hT : 0 < T) :
    ∃ δ L : ℝ, 0 < δ ∧ 0 < L ∧ ∀ (β : Band) (i : ℕ), (2:ℝ)^i * m β ≤ D →
      let ν := XY.freeState (β:ℝ)
      Charge.Regular (B ν) (-slope) C (2^i) →
      ∀ (x y u : Site) (G W : ℝ), 0 < G → 0 < W →
      (∀ w ∈ move u (box (8*2^i)), Remote ν x K G w) →
      fourPoint ν x y u u ≤ T * G * W →
      ∃ E ⊆ move u (box (8*2^i)), δ * (↑(2^i:ℕ):ℝ)^3 ≤ (E.card:ℝ) ∧
        ∀ w ∈ E, fourPoint ν x y u w * relative β i ≤ L * G * W := by
  obtain ⟨δ,a,hδ,ha,N,hmany⟩ := many hC hc hd
  let M := columnCost K * T / (a*c)
  have hM : 0 < M := by
    have hp := columnCost_pos K
    unfold M
    positivity
  refine ⟨min (δ/2) (((2:ℝ)^N)^3)⁻¹,max (2*M/δ) (2*T),by positivity,by positivity,?_⟩
  intro β i hm ν hr x y u G W hG hW hrem hdiag
  have hu : u ∈ move u (box (8*2^i)) := by simp [mem]
  have hβ := in_band β.property
  have hq := relative_pos hβ.1 i
  rcases le_or_gt N i with hi|hi
  · obtain ⟨E,hE,hvol,he⟩ := hmany β i hi hm hr (x-u)
    have hs : move u E ⊆ move u (box (8*2^i)) := Finset.map_subset_map.mpr hE
    have h (w) (hw : w ∈ move u E) :
        (↑(2^i:ℕ):ℝ) ≤ ‖w-u‖ ∧ a * B ν (2^i) * twoPoint ν (x-u) ≤ fourPoint ν u u w x := by
      have hw' : w-u ∈ E := by rw [← mem_move u,add_sub_cancel]; exact hw
      rw [Return.Label.center (Active.band β) u w x]
      exact he (w-u) hw'
    have hsum := average hc hd ha hK hT hG hW β i hm (hrem _ hu) hdiag hs
      (fun w hw => hrem w (hs hw)) h
    have hv : δ * (↑(2^i:ℕ):ℝ)^3 ≤ ((move u E).card:ℝ) := by
      rw [move,Finset.card_map]; exact hvol
    have hn (w : Site) : 0 ≤ fourPoint ν x y u w * relative β i :=
      mul_nonneg (fourPoint_nonneg hβ.1.le _ _ _ _) hq.le
    obtain ⟨F,hF,hV,hf⟩ := small hδ hM hG hW hn hv hsum
    refine ⟨F,hF.trans hs,(mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)).trans hV,
      fun w hw => ?_⟩
    exact (hf w hw).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left ..) hG.le) hW.le)
  · refine ⟨{u},Finset.singleton_subset_iff.mpr hu,?_,?_⟩
    · rw [Finset.card_singleton,Nat.cast_one,Nat.cast_pow,Nat.cast_two]
      refine (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)).trans ?_
      rw [inv_mul_le_iff₀ (by positivity),mul_one]
      exact pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ one_le_two hi.le) _
    · intro w hw
      obtain rfl := Finset.mem_singleton.mp hw
      refine (mul_le_mul hdiag (relative_le β.property i) hq.le (by positivity)).trans ?_
      rw [show T * G * W * 2 = 2*T*G*W by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) hG.le) hW.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split
