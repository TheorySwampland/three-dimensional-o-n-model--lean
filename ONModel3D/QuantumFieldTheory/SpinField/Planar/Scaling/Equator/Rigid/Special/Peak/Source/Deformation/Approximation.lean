module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Deformation.Drift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Fixing the scalar coefficient before the spin radius
allows a different rate of closing for the magnetic mask. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Deformation

open Filter MeasureTheory Real Set Cloud
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame Pricing PositiveSource)
open Equator.Quiet.Profile.Price (Paid)
open Stress.Fixed Critical
open Decay (Mask probe)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ} {F : ℕ → Frame}
    {a b : ℕ → ℝ} {p : ℕ → Site} {g w : ℕ → Point 2 → ℝ}
    {φ : ℝ → ℝ} {v t d B L : ℝ} {A : ℝ → Mask}

theorem approximation (h : Setup u F ν (Reference.reading F a)) (hu : Fine u F)
    (P : Pricing ν B) (he : ∀ᶠ i in u, PositiveSource (g i) B)
    (hd : 0 < d) (hs : 8*d ≤ 1) (hx : Cloud.Endpoint u F a b p g w φ v t d L)
    (hh : Drift φ) (ha : Changes A) (c : ℝ) :
    Decay.Approx u F a b p g w d (reading φ v t c A) := by
  refine ⟨fun _ hε => ha.small _ _ _ _ hε,fun ε hε => ?_⟩
  have ht := tendsto_atTop_add_const_right atTop c tendsto_id
  have hq : 0 < ε/4 := by positivity
  have hs' := h.sensor hu P he hd hs p
  obtain ⟨M,hM,hm⟩ := hs'.point
  have hb := ht.eventually (hs'.bare 1 one_pos)
  have hδ := (correction hh v t c).abs.mul_const (1+M)
  rw [abs_zero,zero_mul] at hδ
  have hz := (radius c).eventually (changes h hu P he hd p none ha hq)
  have hi := hx.approx _ hq
  rw [shrinking,eventually_curry_iff] at hi ⊢
  filter_upwards [ht.eventually hi,hδ.eventually_le_const hq,hz] with r hr hδ' hz'
  let k := coefficientValue φ r v (t+c)
  have hk : 0 < |k|+1 := by positivity
  have hj := (radius c).eventually (changes h hu P he hd p (some 0) ha (div_pos hq hk))
  filter_upwards [ht.eventually hr,hb,hj] with s hs₀ hs₁ hs₂
  filter_upwards [hs₀,hm,hs₁,hs₂,hz'] with i h₀ h₁ h₂ h₃ h₄
  let X := Reference.scalar (F i) (a i)
  have hv : Paid ((F i).region (p i) d) ((F i).site (g i))
      (shield (F i) X (some 0) (p i) (exp (-(s+c))) (g i)) (1+M) := h₂.symm.apply h₁
  have hm' := (hv.smul (k - coefficientValue φ (r+c) v t)).mono hδ'
  have hn := (h₃.smul k).mono ((mul_le_mul_of_nonneg_right (lt_add_one |k|).le
    (div_pos hq hk).le).trans_eq (mul_div_cancel₀ _ hk.ne'))
  have hy := (h₄.neg.add hn).add hm'
  have hl := leg_difference (F i) (a i) (p i) (g i) φ v t c r s A
  have hu' : Paid ((F i).region (p i) d) ((F i).site (g i))
      (model (F i) (a i) (p i) (g i) φ v t (r+c,s+c) -
        Decay.corrected (F i) X (g i) (p i) (reading φ v t c A (r,s))) (ε/4 + ε/4 + ε/4) := by
    rw [hl]
    exact hy
  exact (h₀.trans hu').mono (by linarith)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Deformation
end
