module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Triple.Short
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.Double
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Exchange.Result
import Mathlib.Tactic.Abel

/-! Right column of the three-mark exchange in exact.md (6).
At a doubled site the second remote label is exchanged again.
At the ordinary endpoints the two remote labels are reserved
together until the last pairing. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple

open NonGaussian Scaling.Collision Split
open StatisticalMechanics.PhaseDiagram.XY (evaluation)
open Bridge.Chain.Lattice (crossed crossed_upper word_eq)
open Bridge.Arm (labels labels_cons labels_nil legSum_cons legSum_nil)
open Dipole (corr corr_dipole corr_leg)
open Fusion.Estimate.Triple (background partner_pair)

variable {ν : State} {x t u y w p s : Site} {K a b d m L : ℝ}

private theorem exchange_double (hν : IsFreeBoundaryState betaChi ν) {q : Site}
    (he : evaluation w * evaluation y = evaluation s * evaluation q) :
    second ν x t y w p s * twoPoint ν (x-s) ≤
      crossed ν x p s q * U ν x t s s + U ν s s x p * U ν x t s q := by
  have hU (a b c d : Site) :
      U ν a b c d = corr ν (evaluation a * evaluation b / (evaluation c * evaluation d)) :=
    rfl
  rw [show U ν s s x p = U ν x p s s from Bridge.fourPoint_swap ν s s x p,
    hU,hU,hU,crossed,← corr_dipole hν x s,second,background,he]
  refine (corr_leg hν _ _ t [p] [s,q] ?_).trans_eq ?_
  · simp only [labels_cons,labels_nil,mul_one]
    apply word_eq
    simp only [ofMul_div,ofMul_mul]
    abel
  rw [legSum_cons,legSum_cons,legSum_nil,add_zero]
  congr 3 <;> apply word_eq <;> simp only [ofMul_div,ofMul_mul] <;> abel

private theorem second_double (hν : IsFreeBoundaryState betaChi ν)
    (hK : 0 < K) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hm : 0 < m) (hL : 0 < L)
    (h : Data ν x t u y w p K a b d m L) (hs : s ∈ [w,y]) :
    second ν x t y w p s ≤ 6 * K^3 * (L*b*d + L*m) := by
  obtain ⟨q,hq,he⟩ : ∃ q ∈ [w,y], evaluation w * evaluation y = evaluation s * evaluation q := by
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨y,by simp,rfl⟩
    · obtain rfl := List.mem_singleton.mp hs
      exact ⟨w,by simp,mul_comm _ _⟩
  have mem {z : Site} (hz : z ∈ [w,y]) (r : Site) : z ∈ [w,y,r] :=
    List.mem_append_left [r] hz
  have pair {z r : Site} (hz : z ∈ [w,y]) (hr : r ∈ [w,y]) :
      twoPoint ν (x-z) * twoPoint ν (p-r) ≤ K * a * d :=
    mul_le_mul (h.upper z (mem hz p)) (h.pair r (mem hr u))
      (Threshold.twoPoint_nonneg hν _) (by positivity)
  have hc := (crossed_upper hν x p s q).trans (add_le_add (pair hs hq) (pair hq hs))
  have h₁ := mul_le_mul hc (h.diagonal s hs) (nonneg hν _ _ _ _) (by positivity)
  have h₂ := mul_le_mul (h.one s hs) (h.both s (mem hs u) q (mem hq u))
    (nonneg hν _ _ _ _) (by positivity)
  have h₀ : 0 ≤ second ν x t y w p s := Dipole.corr_nonneg hν _
  refine le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left (h.lower s hs) h₀).trans
    ((exchange_double hν he).trans ((add_le_add h₁ h₂).trans ?_))) (div_pos ha hK)
  rw [← mul_div_assoc,le_div_iff₀ hK]
  linarith only [show 0 ≤ K^3 * a * L * b * d by positivity,
    show 0 ≤ K^3 * a * L * m by positivity]

theorem right (hν : IsFreeBoundaryState betaChi ν) : Right ν := by
  intro K hK
  have hp : 0 < K := zero_lt_one.trans_le hK
  have hpow : K ≤ K^3 := le_self_pow₀ hK (by decide)
  refine ⟨6 * K^3,by positivity,?_⟩
  intro x t u y w p a b d m L ha hb hd hm hL h
  refine ⟨fun _ hs => second_double hν hp ha hb hd hm hL h hs,?_,?_⟩
  · have hword : background x y w p * evaluation t / evaluation u =
        evaluation x * evaluation t * labels [p] / labels [w,y,u] := by
      simp only [background,labels_cons,labels_nil,mul_one]
      apply word_eq
      simp only [ofMul_mul,ofMul_div]
      abel
    rw [second,hword]
    have hr := partner_pair hν x t [p] [w,y,u] rfl hd.le (show 0 ≤ K * L by positivity)
      (fun q hq => (List.mem_singleton.mp hq).symm ▸ h.pair) h.both
    rw [show ([w,y,u].length.factorial : ℝ) = 6 by norm_num [Nat.factorial],
      show [p].length = 1 from rfl,pow_one] at hr
    refine hr.trans ?_
    linarith only [mul_le_mul_of_nonneg_right hpow (mul_pos hL hd).le]
  · have hword : background x y w p * evaluation t / evaluation p =
        evaluation x * evaluation t * labels [] / labels [w,y] := by
      simp only [background,labels_cons,labels_nil,mul_one]
      apply word_eq
      simp only [ofMul_mul,ofMul_div]
      abel
    rw [second,hword]
    have sub : [w,y] ⊆ [w,y,u] := fun _ hq => List.mem_append_left [u] hq
    have hr := partner_pair hν x t [] [w,y] rfl hd.le (show 0 ≤ K * L by positivity)
      (by simp) (fun q hq r hr => h.both q (sub hq) r (sub hr))
    rw [show ([w,y].length.factorial : ℝ) = 2 by norm_num [Nat.factorial],
      List.length_nil,pow_zero,mul_one] at hr
    refine hr.trans ?_
    linarith only [mul_le_mul_of_nonneg_right hpow hL.le, mul_pos hp hL]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple
