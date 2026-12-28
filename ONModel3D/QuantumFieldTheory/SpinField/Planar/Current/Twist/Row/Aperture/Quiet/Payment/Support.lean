module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Completion.Payment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Removal

/-! Use the actual positive test price of the larger box. At the
smaller box any strict upper bound on the eventual price suffices.
The endpoint charts use the ordinary retained masses with the
field removed, and the same test witnesses all six payments. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Quiet

open Filter NonGaussian Budget StatisticalMechanics PhaseDiagram
open NonGaussian.Threshold (betaChi_pos free_at_chi)
open Scaling.Thermal.Length
open Region (position place)
open Critical (slidingConstant)
open Completion (Supported)

variable {l i j k₀ k J I : ℕ} {α τ K θ B C : ℝ} {L : List Budget.Segment}
local notation "χ" => dyadicLog (X betaChi)
local notation "ν" => XY.freeState betaChi

open PhaseDiagram.Threshold (Side Cube)
open Surface (part Face events chart)
open Weak (level)
open scoped ENNReal Classical

variable {s t N d : ℕ}

theorem retained (hl : 4 ≤ l) (ht : 1 ≤ t) (hs : (l+2)*t ≤ s)
    (hslide : slidingConstant * t ≤ s) (hB : 0 < B) (hC : Region.price l t < C)
    (hw : ∃ᶠ P : Side in atTop, Region.Witness P l s B)
    (hfit : (l+5)*t ≤ 2^d) (hd : ∀ e ∈ L, d ≤ e.u)
    (hL : Admissible χ α k₀ k J N L) (hlay : Surface.Layout θ k₀ k N s t L)
    (hK : 2 ≤ K) (hτ : τ ≤ 1)
    (hstep : ∀ᶠ P : Side in atTop, 2*(4*s+1) < P.val →
      ∀ (o x : Cube P) (q : Cube P → ℝ), Fresh (ball (4*s) o) q → x ∉ ball (3*s) o →
      ∀ (b : Face) (a : ℕ) (ha : a < L.length), I ≤ a →
        let T := ((box (3*s)).filter (· ∈ part s N b)).image (place o)
        let M := Height.mass Height.Experiment.law T
          (Bridge.ordinary (Region.graph P) q x) (1-τ/2) L
          (events (chart s b) (position o) K 7 θ k₀ k L)
        M (a+1) ≤ ENNReal.ofReal (Long.cost ν τ k L[a]) * M a) :
    B / C ≤ (343 * 64 * 12 * (2*6)) * Height.Wave.U θ k₀ L *
      ((t : ℝ)/s) * (X betaChi s / X betaChi t) *
      ((L.drop I).map (Long.cost ν τ k)).prod := by
  have hl' : 1 ≤ l := by omega
  have hc : 0 < C := (zero_lt_one.trans_le (Region.price_ge hl' t)).trans hC
  have hp := Susceptibility.Kernel.tendsto_side.eventually (eventually_gt_atTop (2*(4*s+1)))
  obtain ⟨P,hW,hP,hu,hω⟩ :=
    (hw.and_eventually (hp.and ((Region.above_price hl' hC).and hstep))).exists
  obtain ⟨o,S,hS,q,hq,x,hx,hm,h,hh,v,hv,hv',f,hf,hf',hcap,hbad⟩ := hW
  have h₄ := Nat.mul_le_mul_right s hl
  have h₆ := (Nat.mul_le_mul_right t (by omega : 6 ≤ l+2)).trans hs
  have hts := (Nat.le_mul_of_pos_left t (by omega : 0 < l+2)).trans hs
  have hq' : Fresh (ball (4*s) o) q :=
    ⟨hq.1,hq.2.1,fun _ hi => hq.2.2 _ (ball_mono o h₄ hi)⟩
  have hx' : x ∉ ball (3*s) o := fun hi => hx (ball_mono o (by omega) hi)
  have ho : position o x ∉ box (2*s) :=
    fun hi => hx' (Region.mem_iff.mpr (Critical.Cut.box_subset (by omega) hi))
  let loc (i : Option (Cube P)) := i.elim (position o x) (position o)
  have hloc (i) : loc (some i) = position o i := rfl
  have hy (i) (hi : i ∈ box (3*s)) : position o (place o i) = i :=
    Region.position_place (by omega : 2*(3*s) < P.val) o hi
  let Z := ((L.drop I).map (Long.cost ν τ k)).prod
  have hZ : 0 < Z := Removal.product_pos (fun e _ => Removal.cost_pos τ k e) I
  have hY : 0 < Z * ((box (3*s)).card * Jump.mean (Region.graph P) q (place o)
      (box (3*s)) x) := by
    rw [Pressure.box_card]
    positivity
  have hr : 0 ≤ 1-τ/2 := by linarith only [hτ]
  obtain ⟨u,ha,he⟩ := hlay.payment (S := S) (hf := hh) (a := 1-τ/2)
    (Q := Source.table q v) (μ := Height.Experiment.law)
    (by norm_num : (7 : ℝ) ≤ 7) hK ht (by omega : 1 ≤ l+2) h₆ hfit hd hloc hy ho
    (Region.position_step (by omega : 2*(2*s+1) < P.val) o) hY
    (fun b => Removal.chart_price (b := b) (p := I) hq.1 hv.le hloc hL hr
      (fun e _ => Removal.cost_pos τ k e) (hω hP o x q hq' hx' b))
  have hb : betaChi ∈ Set.Ioc (0:ℝ) betaChi := ⟨betaChi_pos,le_rfl⟩
  have hlevel : level betaChi s ≤ level betaChi t := by
    simpa only [one_mul] using Weak.level_slide hb ht hts
      (H := 1) (by simpa only [one_pow,one_mul] using hslide)
  have hpay := Removal.periodic_payment u hu hl (by omega) ht hs (by omega) hP hc.le
    (hS.mono_right (ball_mono o h₄)) hq' hx' hv hv' hf
    (hf'.trans (mul_le_mul_of_nonneg_right hlevel (Real.sqrt_nonneg _))) hcap ha
  have hU := mul_pos (by norm_num : (0:ℝ) < 64)
    (Surface.factor_pos θ k₀ L)
  refine (Removal.ratio hb ht (ht.trans hts) hB hc hU (by positivity : 0 ≤ 2*6*Z)
    hm.le hf.le hbad hpay (by simpa only [mul_assoc] using he)).trans_eq ?_
  unfold Surface.factor Z
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Quiet
