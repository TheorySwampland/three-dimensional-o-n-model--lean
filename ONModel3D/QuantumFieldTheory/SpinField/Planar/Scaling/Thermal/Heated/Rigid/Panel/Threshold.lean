module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Panel.Transfer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Interior
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Cube
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! A single threshold on the mean normalized dipole response suffices
for all word averages up to a prescribed degree, uniformly below the
mass cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Panel

open Critical Finset StatisticalMechanics.PhaseDiagram XY
open NonGaussian.Bridge.Arm (readCharge readCharge_one)
open Length.Weak (level level_pos level_sq)
open Detect (Row)
open Heat (cosine)
open scoped BigOperators

variable {β N g a ε D : ℝ} {r R k : ℕ} {ν : Collision.State} {p : Charge Site}

def score (ν : Collision.State) (p : Charge Site) (r : ℕ) (N g : ℝ) (k : ℕ) : ℝ :=
  mean r k (normalized (value ν p N) g k)

theorem Control.zero (h : Control β ν p r R N g) : score ν p r N g 0 = 0 := by
  have hu : outer ν p (cosine 1) = 0 := by
    rw [← outer_response,Heat.Angle.response,Heat.Angle.pair,mul_one,div_one,readCharge_one,
      add_self_div_two,div_self h.pos.ne',sub_self]
  simp [score,mean,word_zero,normalized,value,hu]

theorem threshold (ha : 0 < a) (hD : 0 < D) (n : ℕ) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ β ν p r R N g, Control β ν p r R N g → Lower ν r g a →
      Envelope (cap β R) r g D → score ν p r N g 1 ≤ δ →
        ∀ k ≤ n, score ν p r N g k ≤ ε := by
  induction n generalizing ε with
  | zero =>
    refine ⟨1,zero_lt_one,fun _ _ _ _ _ _ _ h _ _ _ k hk => ?_⟩
    rw [Nat.eq_zero_of_le_zero hk,h.zero]
    exact hε.le
  | succ n ih =>
    have hB : 0 < balance a D n := by unfold balance price; positivity
    let t := (a*ε/3) / balance a D n
    have ht : 0 < t := by unfold t; positivity
    obtain ⟨δ,hδ,hi⟩ := ih (show 0 < min ε (a*ε/3*t) by positivity)
    refine ⟨min δ (ε/3*t^2),by positivity,fun β ν p r R N g h hl he hs k hk => ?_⟩
    have h₀ := hi β ν p r R N g h hl he (hs.trans (min_le_left ..))
    by_cases hkn : k ≤ n
    · exact (h₀ k hkn).trans (min_le_left ..)
    rw [show k = n+1 by omega]
    have h₁ : score ν p r N g n / t ≤ a*ε/3 :=
      (div_le_iff₀ ht).mpr ((h₀ n le_rfl).trans (min_le_right ..))
    have h₂ : t * balance a D n = a*ε/3 := div_mul_cancel₀ _ hB.ne'
    have h₃ : a/t^2 * score ν p r N g 1 ≤ a*ε/3 := by
      refine (mul_le_mul_of_nonneg_left (hs.trans (min_le_right ..))
        (show 0 ≤ a/t^2 by positivity)).trans_eq ?_
      field_simp
    apply le_of_mul_le_mul_left _ ha
    exact (h.transfer ha hl he ht n).trans ((add_le_add (add_le_add h₁ h₂.le) h₃).trans_eq
      (by ring))

theorem lower_bound : ∃ s : ℕ, 2 ≤ s ∧ ∃ a > (0:ℝ), ∀ β ν, Row β ν → ∀ r : ℕ,
    s ≤ r → (r:ℝ) * m β ≤ 1 → Lower ν r (level β r ^ 2) a := by
  obtain ⟨η,hη,c,hc,_,_,hg⟩ := Length.Remote.growth Current.bounded_twist
  obtain ⟨s,a,_,ha,h⟩ := Record.Axis.restricted_multiple 6
    (show (1:ℝ) ≤ 3/2 + η by linarith) (inv_pos.mpr hc)
  refine ⟨max 2 s,le_max_left ..,a,ha,fun β ν hν r hr hm i => ?_⟩
  have hb := Length.in_band hν.band
  have hv := Length.Return.Active.of_mem hb
  have hp := level_pos hb (by omega : 1 ≤ r)
  rw [normalized,pow_one,le_div_iff₀ (sq_pos_of_pos hp),level_sq hb,hν.state]
  refine (h hv.regular (by omega : s ≤ r) (hg.history hc hν.band hm)).trans ?_
  refine le_trans (hv.magnetic_order.axis_le ?_) (hv.corr_dipole i.1.val i.2.val).symm.le
  exact (NonGaussian.Charge.Cube.l1_le (sub_mem_double_box i.1.property i.2.property)).trans
    (by omega)

def Small (β : ℝ) (ν : Collision.State) (p : Charge Site) (r : ℕ) (N δ : ℝ) : Prop :=
  (𝔼 d : Ends r, outer ν p (cosine (atom Subtype.val d))) ≤ δ * N * level β r ^ 2

theorem word_threshold (n : ℕ) (hε : 0 < ε) :
    ∃ s : ℕ, 2 ≤ s ∧ ∃ δ > (0:ℝ), ∀ β ν p r R N,
      Control β ν p r R N (level β r ^ 2) → s ≤ r → (2*r:ℝ) * m β ≤ 1 →
      Small β ν p r N δ → ∀ k ≤ n,
        (∑ b : Labels r k, outer ν p (cosine (word Subtype.val b))) ≤
          ε * N * ((box r).card * level β r)^(2*k) := by
  obtain ⟨s,hs,a,ha,hl⟩ := lower_bound
  obtain ⟨D,hD,he⟩ := envelope_square
  obtain ⟨δ,hδ,ht⟩ := threshold ha hD n hε
  refine ⟨s,hs,δ,hδ,fun β ν p r R N h hr hm hd k hk => ?_⟩
  have hN := h.norm
  have hg := h.unit
  have hβ := h.row.band
  have hm' : (r:ℝ) * m β ≤ 1 := (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (Nat.cast_nonneg _) one_le_two) (m_nonneg (Length.in_band hβ))).trans hm
  have hd' : score ν p r N (level β r ^ 2) 1 ≤ δ := by
    rw [score,← mean_atom]
    simp only [normalized,value,pow_one,← expect_div]
    rw [div_le_iff₀ hg,div_le_iff₀ hN,mul_right_comm δ]
    exact hd
  have hh := ht β ν p r R N _ h (hl β ν h.row r hr hm') (he β hβ r R (hs.trans hr) h.fits hm)
    hd' k hk
  have hn : 0 < (Fintype.card (Labels r k):ℝ) := by
    let _ : Nonempty (Point r) := ⟨⟨0,mem_box_norm.mpr (by simp)⟩⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  simp only [score,mean,normalized,value,← expect_div,Fintype.expect_eq_sum_div_card] at hh
  rw [div_le_iff₀ (pow_pos hg _),div_le_iff₀ hN,div_le_iff₀ hn] at hh
  refine hh.trans_eq ?_
  simp only [Labels,Block,Point,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_coe,Nat.cast_mul,Nat.cast_pow,mul_pow,pow_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Panel
end
