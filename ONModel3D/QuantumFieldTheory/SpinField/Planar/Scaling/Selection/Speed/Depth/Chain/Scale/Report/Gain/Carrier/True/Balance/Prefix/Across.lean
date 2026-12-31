module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Prefix.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Gap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Across a gap the energy on either side cancels against normalization when the test is on the opposite side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report
open Recovery.Letter (Word)
open Recovery.Layer.Band (domain)
open scoped Classical

variable {X A B : Type} [Fintype X] {m n N k : ℕ} {b : Site → X → A} {c : Site → X → B}
    {p : Law (Word X N)} {h : box n ⊆ box N} {M D ε ρ : ℝ}
    {F G : Word X N → ℝ} {v : ↥(box N)}
open Selection.Speed.Depth.Radial.Magnetic.Actual.Update
variable {I : Type} {u : Word X N → I} {d : ℕ} {S T : ↥(box N) → Prop}
    {Z : Word X N → ℝ} {P : Precision}

def Across (p : Law (Word X N)) (u : Word X N → I) (k : ℕ) (ρ : ℝ)
    (S T : ↥(box N) → Prop) : Prop :=
  ∀ {F G : Word X N → ℝ} {M D : ℝ}, 0 < M → (∀ x, |F x| ≤ M) → ReadsOn S F →
    0 < D → (∀ x, |G x| ≤ D) → ReadsOn T G → Moment p k (M*(2*D)*ρ) (cov p u F G)

theorem Barrier.across (hs : Barrier p b m h ε) (hk : 0 < k) (hρ : 0 ≤ ρ) (hε : ε ≤ ρ^k) :
    Across p (chart b) k ρ (fun i => i.val ∈ box m) (fun i => i.val ∉ domain n) := by
  intro F G M D hM hf hF hD hg hG
  exact hs.cov hk hρ hε hM hf hF hD hg (fun x y _ e => hG x y e)

theorem Across.symm (hs : Across p u k ρ S T) : Across p u k ρ T S := by
  intro F G M D hM hf hF hD hg hG
  rw [cov_comm]
  exact (hs hD hg hG hM hf hF).mono (le_of_eq (by ring))

theorem Across.mixed (hs : Across p u k ρ S T) (hρ : 0 ≤ ρ) (hM : 1 ≤ M)
    (hf : ∀ x, |F x| ≤ M) (hF : ReadsOn S F)
    (hg : ∀ x, |G x| ≤ M) (hG : ReadsOn T G)
    (hz : ∀ x, |Z x| ≤ M) (hZ : ReadsOn S Z) :
    Fibre.Mixed p u d k (2*M^(d+1)*ρ) F G Z := by
  intro i j hij
  have hm := zero_lt_one.trans_le hM
  refine (hs (show 0 < M^(i+1) by positivity)
    (F := fun y => Z y*F y^i) ?_ ?_ (show 0 < M^j by positivity)
    (G := fun y => G y^j) ?_ ?_).mono ?_
  · intro x
    rw [abs_mul,abs_pow,pow_succ']
    exact mul_le_mul (hz x) (pow_le_pow_left₀ (abs_nonneg _) (hf x) i) (by positivity) hm.le
  · intro x y e
    exact congrArg₂ (· * ·) (hZ x y e) (congrArg (· ^ i) (hF x y e))
  · intro x
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hg x) j
  · intro x y e
    exact congrArg (· ^ j) (hG x y e)
  rw [mul_left_comm,← pow_add]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hM (by omega)) zero_le_two) hρ

theorem Across.cancel (hs : Across p u k P.E S T) (hk : 0 < k) (hu : Fibre.Budget P d)
    (hf : ∀ x, |F x| ≤ P.H^12) (hF : ReadsOn S F)
    (hg : ∀ x, |G x| ≤ P.H^12) (hG : ReadsOn T G)
    (hz : ∀ x, |Z x| ≤ P.H^12) (hZ : ReadsOn S Z) :
    Moment p k (P.err (24*(d+1)+1))
      (fun x => Fibre.response p u d (F+G) Z x - Fibre.response p u d F Z x) := by
  have ho : ∀ x : Word X N, |(1 : Word X N → ℝ) x| ≤ P.H^12 :=
    fun _ => by rw [Pi.one_apply,abs_one]; exact P.pow_one_le _
  have hc := Fibre.cancel (n := d) hk (P.pow_one_le _) hf hg hz
    (hs.mixed P.positive.le (P.pow_one_le _) hf hF hg hG ho (fun _ _ _ => rfl))
    (hs.mixed P.positive.le (P.pow_one_le _) hf hF hg hG hz hZ)
  refine hc.mono (le_trans (le_of_eq ?_)
    ((mul_le_mul_of_nonneg_right hu.separation (P.err_nonneg (24*(d+1)))).trans_eq (P.err_next _)))
  simp only [Precision.err,← pow_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
