module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Partial
import Mathlib.Tactic.Positivity

/-! Use the same finite word for an observable and its common-window
reading. An individual layer above the cutoff has a small moment by itself. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory Reference UniqueCFT.Report
open Meet.Taylor (table logChange)
open Meet.Reading (Hilbert project)
open Recovery.Letter (Word)
open Real (exp)
open scoped Classical

variable {P : Precision} {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {hp : ∀ S x, 0 < entries p S x} {hq : ∀ S x, 0 < entries q S x}
    {i j n k r N : ℕ} {V : Finset Site} {d D : ℝ}

open Feedback (summed)
open Tier (Slim lo)
open Filter
open scoped Topology
variable {f g : ∀ r, Word A r → ℝ} {X Y Z : Hilbert p}

variable {s : ℕ}

def stub (P : Precision) (f : ∀ r, Word A r → ℝ) (s r : ℕ) (x : Word A r) :=
  if r ≤ s then trimLayer P f r x else 0

def trimmed (P : Precision) (f : ∀ r, Word A r → ℝ) (s : ℕ) :=
  partialWord (trimLayer P f) s

theorem layer_decay (hf : Decays p k d D f) (r : ℕ) :
    layer_size p k f r ≤ D*exp (-(d*r)) := by
  have he := (hf.summable.le_tsum r (fun _ _ => mul_nonneg (Real.exp_pos _).le lpNorm_nonneg)).trans
    hf.bound
  have hi := mul_le_mul_of_nonneg_right he (Real.exp_pos (-(d*r))).le
  rwa [mul_right_comm,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul] at hi

theorem stub_moment (hp : ∀ S x, 0 < entries p S x)
    (hk : 0 < k) (hd : 0 < d) (hD : D ≤ P.H) (hf : Decays p ((P.reserve+1)*k) d D f)
    (he : exp (-(d*s)) ≤ P.E) (r : ℕ) :
    Moment (table p hp (box r)) k (P.err 1) (fun y => f r y - stub P f s r y) := by
  by_cases hr : r ≤ s
  · simp only [stub,ite_eq_left hr]
    exact layer_trim hp hd hD hf r hk
  simp only [stub,ite_eq_right hr,sub_zero]
  have hh := hf.mono (Nat.le_mul_of_pos_left k (Nat.succ_pos P.reserve)) le_rfl le_rfl
  have hb := (layer_decay hh r).trans (mul_le_mul hD
    ((Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (le_of_not_gt fun h => hr h.le)) hd.le))).trans he)
    (Real.exp_pos _).le P.pos.le)
  have hm : NormLE p k (P.H*P.E) ((Hilbert.tests p).expand (box r) (f r)) :=
    ⟨Transport.expand_memLp ..,hb⟩
  rw [Precision.err,pow_one]
  exact hm.word hk hp

theorem trim_origin (hp : ∀ S x, 0 < entries p S x)
    (hk : 2 ≤ k) (hd : 0 < d) (hD : D ≤ P.H) (hf : Decays p ((P.reserve+1)*k) d D f)
    (hs : ((s+1:ℕ):ℝ) ≤ P.H) (he : exp (-(d*s)) ≤ P.E) :
    NormLE p k (P.err 3) (summed p f - (Hilbert.tests p).expand (box s) (trimmed P f s)) := by
  have hh := hf.mono (Nat.le_mul_of_pos_left k (Nat.succ_pos P.reserve)) le_rfl le_rfl
  exact partial_approx hp hk hd (i := 1) (by rwa [pow_one]) hh hs he fun r _ =>
    layer_trim hp hd hD hf r (by omega)

theorem trim_sharp (hp : ∀ S x, 0 < entries p S x) (hq : ∀ S x, 0 < entries q S x)
    (hk : 2 ≤ k) (hd : 0 < d) (hD : D ≤ P.H) (hf : Decays p ((P.reserve+1)*k) d D f)
    (hs : ((s+1:ℕ):ℝ) ≤ P.H) (he : exp (-(d*s)) ≤ P.E)
    (hc : ∀ r ≤ s, Parcel P (table p hp (box r)) (table q hq (box r)) k n) :
    NormLE q k (P.err (n+5))
      (summed q (sharpen p q f) - (Hilbert.tests q).expand (box s) (trimmed P f s)) := by
  have hh := hf.mono (Nat.le_mul_of_pos_left k (Nat.succ_pos P.reserve)) le_rfl le_rfl
  have hq' := Tier.sharpen_decays hp hq (show 0 < k by omega) hh
  have h₂ : 2*D ≤ P.H^2 := (mul_le_mul_of_nonneg_left hD zero_le_two).trans
    (by simpa only [pow_one] using P.increase (by norm_num : (2:ℝ) ≤ 256) 1)
  refine (partial_approx hq hk hd h₂ hq' hs he (j := n+3) (g := trimLayer P f)
    (fun r hr => ?_)).mono (P.err_mono (by omega))
  refine ((hc r hr).approximate (show 0 < k by omega)
    (g := trimLayer P f r) (j := 2) (fun _ => Spin.cut_bound (P.pow_pos _).le _)
    (layer_trim hp hd hD hf r (by omega))).relax (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
