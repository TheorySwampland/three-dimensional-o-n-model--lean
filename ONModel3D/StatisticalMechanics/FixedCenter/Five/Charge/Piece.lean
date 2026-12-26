module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Charge.Average
import Mathlib.Tactic.Positivity

/-! The negative ordinary mean in the retained slope moment cancels the
signed mean term of the ordinary comparison. This leaves exactly the
imbalance of the preferred squared radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Charge

open MeasureTheory Real Set
open Slope (look good ceiling)

namespace Frame

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (G : Frame V E)
  {x : V → ℝ}

theorem kept_moment (hx : x ∈ Icc 0 G.d) (i : V) (hi : G.r ≤ G.d i) :
    look G.d G.P x i (fun y => G.kept y i ^ G.ℓ) ≤
      G.C * poly G.K * G.d i ^ (-G.ℓ) * (G.bias x i + G.H x i + exp (-G.K)) := by
  have hb := Slope.good_moment G.net G.box G.t hx i G.hk G.hl G.hu
  rw [level_eq] at hb
  simp only [kept, ite_eq_left hi]
  have hp := poly_pos G.K
  have hd := G.box.pos i
  have hm := G.bias_nonneg _ hx i
  have hh := G.high_nonneg _ hx i
  have h1 := mul_le_mul_of_nonneg_right G.bound.kept
    (show 0 ≤ poly G.K * G.d i ^ (-G.ℓ) * (G.bias x i + G.H x i + exp (-G.K)) by positivity)
  refine hb.trans ?_
  unfold bias H at h1 ⊢
  rw [div_eq_mul_inv _ (G.d i ^ G.ℓ), ← rpow_neg hd.le]
  linarith only [h1]

theorem local_piece (hx : x ∈ Icc 0 G.d) (i : V) (hi : G.r ≤ G.d i) :
    G.basic x i + look G.d G.P x i (fun y => G.kept y i ^ G.ℓ) ≤
      G.C * poly G.K * G.d i ^ (-G.ℓ) * (G.excess x i + G.H x i + 2 * exp (-G.K)) := by
  refine (add_le_add le_rfl (G.kept_moment hx i hi)).trans_eq ?_
  rw [basic, ite_eq_left hi, mark, bias, excess]
  ring

theorem piece_small (i : V) (hi : G.d i < G.r) :
    (∫ x, G.piece x i ∂G.μ) = G.C := by
  have := G.left.prob G.box
  simp only [piece, basic, kept, ite_eq_right (not_le.mpr hi), zero_rpow G.pos.ne',
    add_zero, integral_const, probReal_univ, one_smul]

theorem piece_large (i : V) (hi : G.r ≤ G.d i) :
    (∫ x, G.piece x i ∂G.μ) ≤
      G.C * poly G.K * G.d i ^ (-G.ℓ) * (G.delta i / G.d i + G.tail i + 2 * exp (-G.K)) := by
  have := G.left.prob G.box
  have hb := G.integrable (G.basic_cont i)
  have hc := (G.kept_cont i).rpow_const (p := G.ℓ) (fun _ => .inr G.pos.le)
  have hh := G.high_integrable i
  have he := G.integrable (G.excess_cont i)
  have hs : Integrable (fun x => G.excess x i + G.H x i) G.μ := he.add hh
  have hj : Integrable (fun x => G.excess x i + G.H x i + 2 * exp (-G.K)) G.μ :=
    hs.add (integrable_const _)
  have h1 : (∫ x, G.basic x i + look G.d G.P x i (fun y => G.kept y i ^ G.ℓ) ∂G.μ) ≤
      ∫ x, G.C * poly G.K * G.d i ^ (-G.ℓ) * (G.excess x i + G.H x i + 2 * exp (-G.K)) ∂G.μ :=
    integral_mono_ae (hb.add (G.integrable_cond i hc)) (hj.const_mul _)
      ((G.left.ae_mem G.box).mono fun _ hx => G.local_piece hx i hi)
  rw [integral_add hb (G.integrable_cond i hc), G.integral_cond i hc,
    integral_const_mul, integral_add hs (integrable_const _), integral_add he hh, G.high_mean,
    G.excess_mean, integral_const, probReal_univ, one_smul] at h1
  rw [show (fun x => G.piece x i) = (fun x => G.basic x i + G.kept x i ^ G.ℓ) from rfl,
    integral_add hb (G.integrable hc)]
  exact h1

end Frame

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Charge
end
