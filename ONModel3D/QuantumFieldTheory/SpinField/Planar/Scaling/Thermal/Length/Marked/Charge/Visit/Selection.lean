module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Charge.Visit.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Triple.Axis
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.History

/-! A total three-point lower bound on the inner shell suffices.
Pairs avoiding the selected set pay the small threshold twice by
same-sign exchange. Every remaining pair is bounded at the inner
charge record, regardless of the separation of its two ordinary
legs. The sink can be chosen after the constants. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Transfer.Visit

open Filter NonGaussian Bridge Qualification
open NearLeg (factor factor_pos)
open StatisticalMechanics.PhaseDiagram
open Collision (State)
open Collision.Fusion (A)
open Return (Active)

variable {ν : State} {r i : ℕ} {W : Finset Site} {c K ρ C : ℝ}

private theorem triangle (hν : Active ν) (x z w : Site) :
    fourPoint ν 0 0 z w ≤ background ν x 0 z * twoPoint ν w +
      background ν x 0 w * twoPoint ν z := by
  obtain ⟨β,hβ,rfl⟩ := hν
  exact (Arm.finite_sink_triangle hβ.1 w z x).2

private theorem select (L₀ : ℕ) (hc : 0 < c) (hK : 0 < K) :
    ∃ δ > (0:ℝ), ∀ {r : ℕ}, 0 < r → ∀ {ν : State}, Active ν →
      Shell ν r L₀ c →
      (∀ z w : Site, (r:ℝ) ≤ ‖z‖ → (r:ℝ) ≤ ‖w‖ →
        fourPoint ν 0 0 z w ≤ K * A ν r * amplitude ν r) →
      ∀ x : Site, Selected ν x r L₀ δ := by
  let L : ℝ := (2*(L₀:ℝ)+1)^3
  let δ := c / (2 * L * (K + L * factor))
  have hL : 0 < L := by unfold L; positivity
  have hf := factor_pos
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hd,?_⟩
  intro r hr ν hν hs hu x
  obtain ⟨W,hW,hs⟩ := hs
  have ha := hν.A_pos hr
  have hb := hν.amplitude_pos r
  let good := fun z => δ * amplitude ν r ≤ background ν x 0 z
  let E := W.filter good
  let F (z : Site) := (if good z then K else 0) + δ * factor
  have hn (z : Site) : 0 ≤ F z := by unfold F; split <;> positivity
  have he : E ⊆ W := Finset.filter_subset _ _
  refine ⟨E,hW.subset he,?_,fun _ hz => (Finset.mem_filter.mp hz).2⟩
  have hpair (z) (hz : z ∈ W) (w) (hw : w ∈ W) :
      fourPoint ν 0 0 z w ≤ (F z + F w) * (A ν r * amplitude ν r) := by
    by_cases h : good z ∨ good w
    · have hu' := hu z w (hW.distance hz) (hW.distance hw)
      rw [mul_assoc] at hu'
      refine hu'.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      rcases h with h|h
      · refine le_add_of_le_of_nonneg ?_ (hn _)
        unfold F
        rw [ite_eq_left h]
        exact le_add_of_nonneg_right (by positivity)
      refine le_add_of_nonneg_of_le (hn _) ?_
      unfold F
      rw [ite_eq_left h]
      exact le_add_of_nonneg_right (by positivity)
    obtain ⟨hp,hq⟩ := not_or.mp h
    have h₁ := mul_le_mul (not_le.mp hp).le (hW.leg hν hr hw) (hν.twoPoint_nonneg _) (by positivity)
    have h₂ := mul_le_mul (not_le.mp hq).le (hW.leg hν hr hz) (hν.twoPoint_nonneg _) (by positivity)
    refine (triangle hν x z w).trans ((add_le_add h₁ h₂).trans_eq ?_)
    unfold F
    rw [ite_eq_right hp,ite_eq_right hq]
    ring
  have hsum := hs.trans (Finset.sum_le_sum fun z hz => Finset.sum_le_sum (hpair z hz))
  have hnorm : c * (r:ℝ)^6 ≤ 2 * W.card * ∑ z ∈ W, F z := by
    refine le_of_mul_le_mul_right (hsum.trans_eq ?_) (mul_pos ha hb)
    simp only [← Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
      ← Finset.mul_sum]
    ring
  have hw : (W.card:ℝ) ≤ L * (r:ℝ)^3 := hW.card_le hr
  by_contra! hg
  have hcost : (∑ z ∈ W, F z) < δ * (r:ℝ)^3 * K + L * (r:ℝ)^3 * (δ * factor) := by
    simp only [F,Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_right hg hK)
      (mul_le_mul_of_nonneg_right hw (by positivity))
  have ht := hnorm.trans_lt (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
    (mul_le_mul_of_nonneg_left hw zero_le_two) hcost
    (Finset.sum_nonneg fun z _ => hn z) (by positivity))
  apply ht.ne
  unfold δ
  field_simp

theorem selected_of_shell (L₀ : ℕ) (hc : 0 < c) (hC : 1 ≤ C) (hρ : 0 ≤ ρ) (hr : ρ < 3) :
    ∃ δ > (0:ℝ), ∀ (β : Band) (i : ℕ), let ν := XY.freeState (β:ℝ)
      Charge.Regular (amplitude ν) (-ρ) C (2^i) → Shell ν (2^i) L₀ c →
      ∀ x : Site, Selected ν x (2^i) L₀ δ := by
  obtain ⟨Z,hZ,ht⟩ := Ratio.Window.uniform hρ hr
  have hz := zero_lt_one.trans_le hZ
  have hp := zero_lt_one.trans_le hC
  have hs := Critical.slidingConstant_pos
  obtain ⟨δ,hd,h⟩ := select L₀ hc (show 0 < Z * Critical.slidingConstant * C by positivity)
  refine ⟨δ,hd,fun β i hreg hsh => h (r := 2^i) (by positivity) (Active.band β) hsh ?_⟩
  intro z w hz' hw
  exact Return.Triple.regular_pair (Active.band β) hZ (ht β) hreg hz' hw

/-- At the finitely many small radii a single point suffices. Its
diagonal four-point reading is exactly the axial second harmonic. -/
theorem selected_small (N : ℕ) (hN : 0 < N) :
    ∃ δ > (0:ℝ), ∀ (β : Band) (r : ℕ), r ≤ N → ∀ x : Site,
      Selected (XY.freeState β) x r 1 δ := by
  let e := Critical.Drop.axial (XY.freeState (betaChi/2)) N ^ 2
  have he : 0 < e := sq_pos_of_pos (free_axial_pos (half_pos NonGaussian.Threshold.betaChi_pos) N)
  let δ := min ((N:ℝ)^3)⁻¹ (e/2)
  have hd : 0 < δ := lt_min (by positivity) (half_pos he)
  refine ⟨δ,hd,?_⟩
  intro β r hr x
  let ν := XY.freeState (β:ℝ)
  let z : Site := Pi.single 0 (r:ℤ)
  have hν := Active.band β
  have hb := hν.amplitude_pos r
  have hg : twoPoint ν z ≤ 1 := (le_abs_self _).trans (abs_spinTwoPoint_le_one ν z)
  have heq : fourPoint ν 0 0 z z = amplitude ν r ^ 2 := by
    rw [fourPoint_swap,amplitude,Charge.axial,Real.sq_sqrt (hν.kernel_pos _).le]
    change fourPoint ν z z 0 0 = Charge.kernel ν z
    simp only [fourPoint,Charge.kernel,sq,div_mul_div_comm]
  have hh := triangle hν x z z
  rw [heq,← two_mul] at hh
  have hn : 0 ≤ background ν x 0 z := background_nonneg (in_band β.property).1 _ _ _
  refine ⟨{z},⟨Finset.singleton_subset_iff.mpr ?_,?_⟩,?_,?_⟩
  · rw [Critical.mem_box_norm,show ‖z‖ = r by
      rw [show z = -sink r by simp [sink,z],norm_neg,norm_sink]]
    exact Nat.cast_le.mpr (by omega)
  · intro w hw
    rw [Finset.mem_singleton.mp hw]
    refine ⟨fun i => ?_,by simp [z]⟩
    by_cases hi : i = 0 <;> simp [hi,z]
  · rw [Finset.card_singleton,Nat.cast_one]
    exact (mul_le_mul (show δ ≤ ((N:ℝ)^3)⁻¹ from min_le_left _ _)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hr) 3) (by positivity)
      (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity))
  intro w hw
  rw [Finset.mem_singleton.mp hw]
  have hδ : δ ≤ e/2 := min_le_right _ _
  have hlow := mul_le_mul_of_nonneg_right
    (show 2*δ ≤ amplitude ν r from
      (show 2*δ ≤ e by linarith only [hδ]).trans (Ratio.floor β.property hr)) hb.le
  have hhi := mul_le_of_le_one_right hn hg
  rw [sq] at hh
  linarith only [hlow,hh,hhi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Transfer.Visit
