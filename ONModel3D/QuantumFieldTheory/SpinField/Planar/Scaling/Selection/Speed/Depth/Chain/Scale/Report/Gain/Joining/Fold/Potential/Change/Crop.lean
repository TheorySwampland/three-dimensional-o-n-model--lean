module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Change.Operator
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! The common cutoff agrees to high order with the translated individual cutoffs of the layers. Estimate the translated full field against a single finite transfer operator at a prescribed radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Change

open Finset Filter Reference MeasureTheory
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Meet.Reading (positive project Hilbert record)
open Meet.Taylor (table)
open Recovery.Letter (Word)
open Chain.Scale.Report (distance distance_nonneg moment_le)
open Chain.Scale.Report.Gain.Interior (sharp sharp_change discarded_moment good discarded)
open Chain.Scale.Report.Gain.Carrier (Decays sharpen sharp_sum word_moment)
open Chain.Scale.Report.Gain.Carrier.Tier (sharpen_decays)
open Chain.Scale.Report.Gain.Carrier.Balance (partialWord partial_expand NormLE layers_tail)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed expand_one)
open Actual.Update (Layers)
open Actual.Reverse (Test normAt normAt_nonneg normAt_power)
open Real (exp)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {F : Layers A} {k J m n a : ℕ} {D C d y r : ℝ}
    (hp : ∀ L x, 0 < entries p L x) (hq : ∀ L x, 0 < entries q L x)
open Chain.Scale.Report.Gain.Carrier.Balance (crop move_inside expand_crop flow)
open Chain.Scale.Report.Gain.Carrier (lp_localize sharp_translate translated_mean)
open Meet.Restart.Layer (translate)
open StatisticalMechanics (move moveIndex)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open Meet.Reading (Sample)
open UniqueCFT.Report
variable {N s : ℕ} {u : Site}

variable (hP : Homogeneous p) (hQ : Homogeneous q)

section

include hp hq hP hQ

theorem gate_crop (h : StatisticalMechanics.move u (box s) ⊆ box N) (f : Test A s)
    (hJ : 0 < J) (hy : Chain.Scale.Report.distance (2*J) a p q ≤ y) (hk : 0 < k) :
    (table q hq (box N)).mean (fun x =>
      |sharp p q (box N) (f ∘ crop h) x - sharp p q (box s) f (crop h x)|^k) ≤
      4*3^J*Real.sqrt ((table p hp (box s)).mean (fun x => |f x|^(2*k))) *
        ((1+(N:ℝ))^a*y)^J := by
  let G (x : ↥(StatisticalMechanics.move u (box s)) → A) := f (x ∘ moveIndex u (box s))
  have hm : (table p hp (StatisticalMechanics.move u (box s))).mean (fun x => |G x|^(2*k)) =
      (table p hp (box s)).mean (fun x => |f x|^(2*k)) :=
    translated_mean hP hp u (box s) (fun z => |f z|^(2*k))
  have hs (x : ↥(StatisticalMechanics.move u (box s)) → A) :
      sharp p q (StatisticalMechanics.move u (box s)) G x = sharp p q (box s) f (x ∘ moveIndex u (box s)) :=
    sharp_translate hP hQ u (box s) f x
  have ht := sharp_change hp hq h hJ hy hk G
  simp_rw [hs,hm] at ht
  exact ht

theorem crop_moment (hd : 0 < d) (hF : Decays p (2*k) d C F)
    (hk : 0 < k) (hJ : 0 < J) (hy : Chain.Scale.Report.distance (2*J) a p q ≤ y)
    (hu : u ∈ box 1) (hn : 1+n ≤ N) :
    (table q hq (box N)).mean (fun z =>
      |sharp p q (box N) (partialWord F n ∘ crop (move_inside hu hn)) z -
        partialWord (sharpen p q F) n (crop (move_inside hu hn) z)|^k) ≤
      ((n+1:ℕ):ℝ)^k * (4*3^J*C^k*((1+(N:ℝ))^a*y)^J) := by
  let f (H : Layers A) (j : ↥(range (n+1))) (z : Word A N) :=
    H j.val (project (Critical.Cut.box_subset (mem_range_succ_iff.mp j.property))
      (crop (move_inside hu hn) z))
  have hx := (distance_nonneg ..).trans hy
  have hC := lpNorm_nonneg.trans (hF.column hd 0)
  refine (sharp_sum (p := p) hq univ hk (f F) (f (sharpen p q F))
    (C := 4*3^J*C^k*((1+(N:ℝ))^a*y)^J) ?_).trans_eq ?_
  · intro j _
    have he := gate_crop hp hq hP hQ
      (move_inside hu ((Nat.add_le_add_left (mem_range_succ_iff.mp j.property) 1).trans hn))
      (F j.val) hJ hy hk
    refine he.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity))
    rw [word_moment hp _ _ (show 0 < 2*k by omega)]
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [← pow_mul,Nat.mul_comm k 2]
    exact pow_le_pow_left₀ lpNorm_nonneg (hF.column hd _) _
  rw [card_univ,Fintype.card_coe,card_range]

end

section

include hp hq hP hQ

theorem crop_norm (hd : 0 < d) (hF : Decays p (2*k) d C F)
    (hk : 0 < k) (hm : 0 < m) (hy : Chain.Scale.Report.distance (2*(m*k)) a p q ≤ y)
    (hu : u ∈ box 1) (hn : 1+n ≤ N) :
    normAt q k (sharp p q (box N) (partialWord F n ∘ crop (move_inside hu hn)) -
      partialWord (sharpen p q F) n ∘ crop (move_inside hu hn)) ≤
      ((n+1:ℕ):ℝ) * (4*3^(m*k)) * C * ((1+(N:ℝ))^a*y)^m := by
  have hx := (distance_nonneg ..).trans hy
  have hC := lpNorm_nonneg.trans (hF.column hd 0)
  refine (pow_le_pow_iff_left₀ (normAt_nonneg ..) (by positivity) hk.ne').mp ?_
  rw [normAt_power hq hk,mul_pow,mul_pow,mul_pow,← pow_mul]
  have hb : (1:ℝ) ≤ 4*3^(m*k) :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
  refine (crop_moment hp hq hP hQ hd hF hk (Nat.mul_pos hm hk) hy hu hn).trans ?_
  rw [← mul_assoc (((n+1:ℕ):ℝ)^k),← mul_assoc (((n+1:ℕ):ℝ)^k)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_self_pow₀ hb hk.ne') (by positivity))
    (by positivity)) (by positivity)

theorem crop_pass (hk : 2 ≤ k) (hd : 0 < d) (hF : Decays p k d C F)
    (hu : u ∈ box 1) (hn : 1+n = N) (hN : 2*C*exp (-(d*N)) ≤ D)
    (hA : normAt q k (sharp p q (box N) (partialWord F n ∘ crop (move_inside hu hn.le)) -
      partialWord (sharpen p q F) n ∘ crop (move_inside hu hn.le)) ≤ D) :
    NormLE q k (4*D) (through hp q N (translate hP u (summed p F)) -
      translate hQ u (summed q (sharpen p q F))) := by
  have hi : 0 < k := by omega
  have hC := lpNorm_nonneg.trans (hF.column hd 0)
  have he : n+1 = N := by omega
  have ht := layers_tail hk hd hF (n+1)
  have hv := layers_tail hk hd (sharpen_decays hp hq hi hF) (n+1)
  rw [← partial_expand,he] at ht hv
  have ha := ht.mono ((mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left hC one_le_two) (Real.exp_pos _).le).trans hN)
  have hb := through_error hp hq hi (ha.shift hP u) N
  have hc := (hv.mono hN).shift hQ u
  rw [map_sub,map_sub,← expand_crop hP (move_inside hu hn.le),through_word] at hb
  rw [map_sub,← expand_crop hQ (move_inside hu hn.le)] at hc
  exact ((hb.chain (norm_sub hA) hi).chain hc.reverse hi).mono (by linarith)

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Change
end
