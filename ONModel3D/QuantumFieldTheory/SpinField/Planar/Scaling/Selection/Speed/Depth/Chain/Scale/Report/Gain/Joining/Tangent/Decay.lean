module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tangent.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Remote.Transfer
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity

/-! Uniform finite-order contraction on a real stationary arc.
First fix an order and choose the two depths and the error exponent.
Only then shrink the parameter neighborhood to realize the mixing
bound at every dyadic scale beyond a single threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Response

open Reference MeasureTheory Stress QFTInfra.Foundation
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Letter.Packet Letter.Packet.Field Letter.Packet.Field.Mixture
open Meet.Restart.Tagged.Omit (Influence)
open scoped Classical


open Filter
open scoped Topology

variable {ι : Type*} {l : Filter ι} {μ : ι → FieldLaw 2}
    {A : Type} [Fintype A] {m p : ℕ} {Δ : ι → ℝ} {K : ι → Channel (width m) A}
    {W : ι → Reader A} {κ a : ℝ} {φ : Group3 →* Equiv.Perm A}

private theorem scales (h : Decorrelation.Cuts l μ) {M : ℕ} (hM : 0 < M) :
    ∃ n : ℕ, ∀ᶠ i in l, ∀ w ≥ n, Remote (μ i) ((2:ℝ)⁻¹^w) 1 ↑(4*M:ℕ) := by
  obtain ⟨_,hi,_,hd,hr⟩ := eventually_prod_iff.mp
    (h.remote one_pos (by positivity : (0:ℝ) < ↑(4*M:ℕ)))
  have ht := tendsto_pow_atTop_nhdsWithin_zero_of_lt_one
    (by norm_num : (0:ℝ) < (2:ℝ)⁻¹) (by norm_num)
  obtain ⟨n,hn⟩ := eventually_atTop.mp (ht.eventually hd)
  exact ⟨n,hi.mono fun _ hx _ hw => hr hx (hn _ hw)⟩

variable (h : Decorrelation.Cuts l μ) (ha : a ≤ 1/2) (hκ : 0 ≤ κ)
    (hs : (width m:ℝ)^3 * κ^2 < 1)
    (he : ∀ᶠ i in l, ConformalLaw (μ i) (Δ i) ∧ Meet.Mixing.Interior (K i) ∧
      Influence (K i) κ ∧ Contraction (μ i) a φ (G (Δ i) (K i) (W i)))

include h ha hκ hs he

set_option maxHeartbeats 1200000 in
theorem geometric (hp : 2 ≤ p) :
    ∃ C ≥ (1:ℝ), ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ᶠ i in l,
      decays (μ i) a φ (G (Δ i) (K i) (W i)) p C q := by
  induction p, hp using Nat.le_induction with
  | base =>
    refine ⟨1,le_rfl,3/4,by norm_num,by norm_num,?_⟩
    filter_upwards [he] with i hi
    intro V hv n
    have hn := (hi.2.2.2.iterate hv n).2
    have hb : B (μ i) 2 (((G (Δ i) (K i) (W i))^n) V) ≤ B (μ i) 2 V / 4^n := hn
    rw [moment_eq (by decide) hv,moment_eq (by decide) (hi.2.2.2.iterate hv n).1] at hb
    refine le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0)
      (mul_nonneg (by positivity) lpNorm_nonneg) (hb.trans ?_)
    rw [one_mul,mul_pow,← pow_mul,Nat.mul_comm n,pow_mul,div_eq_inv_mul,← inv_pow]
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) n)
      (pow_le_pow_left₀ lpNorm_nonneg (monotone hv (by decide)) 2)
      (sq_nonneg _) (by positivity)
  | succ p hp ih =>
    obtain ⟨C,hC,q,hq,hq',hi⟩ := ih
    have hD : 1 ≤ (width m:ℝ)^3 := one_le_pow₀ (by exact_mod_cast width_pos m)
    have hC' := zero_le_one.trans hC
    obtain ⟨L,hL,T,M,hM,ρ,hρ,hρ',hw⟩ :=
      budget hD hκ hs (by omega : 2 ≤ p+1) hq.le hq' hC'
    obtain ⟨n,hn⟩ := eventually_atTop.mp hw
    obtain ⟨n',hr⟩ := scales h hM
    obtain ⟨B,hB,hb⟩ := descend (T := T) (n₀ := max n n') hD hρ hρ' hL
      (by omega : 0 < p+1)
    refine ⟨B,hB,ρ,hρ,hρ',?_⟩
    filter_upwards [hi,he,hr] with i hd he' hr'
    obtain ⟨hμ,hc,hk,hg⟩ := he'
    have hκ' := unit hD hs
    intro V hv
    refine hb _ _ (fun _ => lpNorm_nonneg) lpNorm_nonneg (fun t => ?_) ?_
    · exact (crude hc hμ (by omega) hk hκ hκ' hg hv t).trans
        (mul_le_mul_of_nonneg_left (monotone hv (by omega)) (by positivity))
    intro w hww v hv'
    have h := estimate hμ ha hc hk hκ hκ' hg hv (by omega : 3 ≤ p+1) hC' hq.le hd
      (hr' w (le_of_max_le_right hww)) (L*w) (T*w+v)
    exact h.trans (hn w (le_of_max_le_left hww) v hv' _ _ lpNorm_nonneg lpNorm_nonneg)

theorem decay {k : ℕ} (hk : 2 ≤ k) :
    ∃ C ≥ (1:ℝ), ∃ d > (0:ℝ), ∀ᶠ i in l, ∀ V, Tangent (μ i) a φ V → ∀ t : ℕ,
    lpNorm (Variation (((G (Δ i) (K i) (W i))^t) V)) k (μ i).toMeasure ≤
      C * Real.exp (-(d*t)) * lpNorm (Variation V) ↑(2*k:ℕ) (μ i).toMeasure := by
  obtain ⟨C,hC,q,hq,hq',hi⟩ := geometric h ha hκ hs he hk
  refine ⟨C,hC,-Real.log q,neg_pos.mpr (Real.log_neg hq hq'),?_⟩
  filter_upwards [hi] with i hd
  intro V hv t
  rw [neg_mul,neg_neg,mul_comm (Real.log q),Real.exp_natCast_mul,Real.exp_log hq]
  exact hd V hv t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Response
end
