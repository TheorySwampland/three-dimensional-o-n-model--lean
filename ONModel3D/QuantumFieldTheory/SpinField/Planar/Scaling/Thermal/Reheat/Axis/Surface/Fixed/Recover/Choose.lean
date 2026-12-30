module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Rim.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Rim.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Chord
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Recover.Choose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Input
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Fix an aperture and a radius law simultaneously for the whole
thermal band. A common panel price follows from the estimate on a
countable convex combination of row entropies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Recover

open Filter Set Real MeasureTheory
open scoped ENNReal
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Equator.Loop Equator.Loop.Probe Equator.Loop.Probe.Tip.Chart
open Equator.Quiet.Chord (panel)
open Equator.Quiet
open Surface.Rim.Series (coeff coeff_pos blend laws monotone buffer)

variable {ρ : ProbabilityMeasure ℝ} {U B T p D : ℝ}

private theorem panel_budget (h : Drift.Input) :
    ∃ δ D : ℝ, 0 < δ ∧ 0 ≤ D ∧ ∀ (τ : Length.Band) (p N : ℝ) (hp : Equator.Loop.Probe.Tip.Chart.Small p)
      (hb : p ≤ 1/100000) (hN : 0 < N) (j : End), 160*p ≤ δ →
      (panel hp hb hN j).price (entropy τ) ≤ D := by
  by_contra! hu
  choose b p N hp hb hN j hδ hv using fun n : ℕ =>
    hu (1/((n:ℝ)+1)) ((n:ℝ)/coeff n) (by positivity)
      (div_nonneg (Nat.cast_nonneg _) (coeff_pos n).le)
  obtain ⟨_,_,a⟩ := h.panels
  have hs := Surface.Rim.Series.shoulders b h.block h.amplitude a (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  obtain ⟨δ,D,h₀,_,hD⟩ := Chord.panel_budget (laws b) (monotone b) (by norm_num) hs.2
  obtain ⟨n,hn⟩ := exists_nat_gt (max D (1/δ))
  have h₁ : 160*p n ≤ δ := by
    have hn' : 1/δ < (n:ℝ) := (le_max_right ..).trans_lt hn
    refine (hδ n).trans ((div_le_iff₀ (by positivity)).mpr ?_)
    linarith only [(div_lt_iff₀ h₀).mp hn',h₀]
  let P := panel (hp n) (hb n) (hN n) (j n)
  have hr := (buffer b P.ha P.hb P.hd).one n (fun i =>
    Equator.Arm.Buffer.nonneg (partition (b i)).exterior P.ha P.hb P.hd P.ad
      (Set.disjoint_union_right.mpr ⟨P.ab.symm,P.bd⟩))
  have hc := hD (hp n) (hb n) (hN n) (j n) h₁
  exact hn.not_ge (((div_lt_iff₀' (coeff_pos n)).mp (hv n)).le.trans
    ((hr.trans hc).trans (le_max_left _ _)))

private theorem one_end (hp : Equator.Loop.Probe.Tip.Chart.Small p) (hb : p ≤ 1/100000)
    (hT : 0 ≤ T)
    (hρ : ∀ᵐ k ∂ρ.toMeasure, k ∈ Ioo (1:ℝ) 2)
    (hd : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ρ.toMeasure ≤ C • (volume : Measure ℝ))
    (j : End) (hD : 0 ≤ D) (h : ∀ τ : Length.Band, ∀ {N : ℝ} (hN : 0 < N),
      (Chord.panel hp hb hN j).price (entropy τ) ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : Length.Band, ∀ {u b a : ℝ},
      u ∈ Ioc 0 (π/2) → 32*p ≤ u/10 → b < π → 32*p ≤ tan (b/2)^2/5 →
      a ≤ p/200 → a ≤ b → ∀ s : ℝ,
      (∫ z, scale s z ^2 * Chord.bill (entropy τ) j u b a z.2 (scale s z) ∂product ρ T) ≤ C := by
  obtain ⟨K,hK,hK'⟩ := Chart.measured hp j hT hρ hd
  have hprice := div_nonneg hD (Chord.speed hp).le
  refine ⟨_,mul_nonneg hK hprice,?_⟩
  intro τ u b a hu hv hb' hw ha hab s
  have hs := strip τ
  obtain ⟨F,hF⟩ := Chord.bill_bound hs j u b a
  exact hK' _ F _ s (Chord.bill_measurable (entropy τ) j u b a) hF hprice fun _ hN =>
    Chord.bill_radial hp hb hs (entropy_reflection τ) (Surface.Rim.exterior τ)
      (partition τ).exterior hN (h τ hN) hu hv hb' hw ha hab

theorem fixed_chord (h : Drift.Input)
    (hT : 0 ≤ T) (hρ : ∀ᵐ k ∂ρ.toMeasure, k ∈ Ioo (1:ℝ) 2)
    (hd : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ρ.toMeasure ≤ C • (volume : Measure ℝ))
    (hU : 0 < U) (hB : 0 < B) :
    ∃ A C : ℝ, 0 < A ∧ 0 ≤ C ∧
    ∀ τ : Length.Band, ∀ u ∈ Icc U (π/2), ∀ b ∈ Ico B π, ∀ a ∈ Ioc 0 A, ∀ s : ℝ, ∀ n : ℕ,
      |test ρ T n s (pointRim (entropy τ) u a) - test ρ T n s (shoulders (entropy τ) b a)| ≤ C*a := by
  obtain ⟨δ,D,hδ,hD,hprice⟩ := panel_budget h
  obtain ⟨p,hp,hb,hpδ,hpu,hpb,hpt⟩ := Chord.choose hδ hU hB
  have hprice' (j : End) (τ : Length.Band) {N : ℝ} (hN : 0 < N) : (Chord.panel hp hb hN j).price (entropy τ) ≤ D :=
    hprice τ _ _ hp hb hN j hpδ
  obtain ⟨K,hK,h₁⟩ := one_end hp hb hT hρ hd .inner hD (hprice' .inner)
  obtain ⟨L,hL,h₂⟩ := one_end hp hb hT hρ hd .outer hD (hprice' .outer)
  have hq : ∀ᵐ k ∂ρ.toMeasure, k ∈ Ioo (1/2:ℝ) 2 :=
    hρ.mono fun _ h => ⟨lt_trans (by norm_num) h.1,h.2⟩
  refine ⟨p/200,6*π*(K+L),by linarith only [hp.pos],by positivity,?_⟩
  intro τ u hu b hβ a ha s n
  have ha' : a ∈ Icc 0 (π/2) := ⟨ha.1.le,by linarith only [ha.2,hb,pi_gt_three]⟩
  have hp' : u ∈ Ioc 0 (π/2) := ⟨hU.trans_le hu.1,hu.2⟩
  have hv : 32*p ≤ u/10 := hpu.trans (div_le_div_of_nonneg_right hu.1 (by norm_num))
  have hab := ha.2.trans (hpb.trans hβ.1)
  have hp₁ := h₁ τ hp' hv hβ.2 (hpt _ hβ) ha.2 hab s
  have hp₂ := h₂ τ hp' hv hβ.2 (hpt _ hβ) ha.2 hab s
  refine (Chord.receipt (strip τ) hq ha' u b T s n).trans ?_
  rw [mul_right_comm (6*π) (K+L) a]
  exact mul_le_mul_of_nonneg_left (add_le_add hp₁ hp₂) (mul_nonneg (by positivity) ha.1.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Recover
end

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Recover

open Equator Equator.Loop Equator.Loop.Time Equator.Loop.Time.Fixed
open Equator.Loop.Time.Fixed.Recover

open MeasureTheory Real Set StatisticalMechanics
open UniqueCFT.Geometry (angleWidth angleWidth_pos)
open scoped ENNReal

variable {x : ℝ}

theorem exists_comparison (hIn : Surface.Drift.Input) (hx : exp x ≤ 1/16) :
    ∃ (n : ℕ) (a D : ℝ) (ρ : ProbabilityMeasure ℝ),
      0 < Ratio.mass 1 n ∧ a ∈ Ioc 0 (exp x/64) ∧ 0 ≤ D ∧
      (∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1:ℝ) 2) ∧
      ∀ τ : Length.Band, ∀ s, |Probe.test ρ 1 n s (read (Surface.entropy τ) x a) - (1/32:ℝ)*
        Probe.test ρ 1 n s (fun R r => Probe.impulse (Surface.entropy τ) R r -
          Probe.central (Surface.entropy τ) R r a)| ≤ D := by
  let ρ : ProbabilityMeasure ℝ := ⟨volume.restrict (Ioo (1:ℝ) 2),by
    constructor
    rw [Measure.restrict_apply_univ,Real.volume_Ioo]
    norm_num⟩
  have hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1:ℝ) 2 := ae_restrict_mem measurableSet_Ioo
  have hρ' : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1/2:ℝ) 2 :=
    hρ.mono fun _ hk => ⟨lt_trans (by norm_num) hk.1,hk.2⟩
  have hd : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ρ.toMeasure ≤ C • (volume : Measure ℝ) := by
    refine ⟨1,by simp,?_⟩
    rw [one_smul]
    exact Measure.restrict_le_self
  obtain ⟨n,hn⟩ := Probe.positive_mass
  have hangle : 0 < 3*angleWidth := mul_pos (by norm_num) angleWidth_pos
  obtain ⟨A,C,hA,hC,hclose⟩ := Surface.Fixed.Recover.fixed_chord hIn
    (T := 1) (by norm_num) hρ hd hangle (show 0 < exp x/32 by positivity)
  let a := min A (exp x/64)
  have ha : a ∈ Ioc 0 (exp x/64) := ⟨lt_min hA (by positivity),min_le_right ..⟩
  have haA : a ∈ Ioc 0 A := ⟨ha.1,min_le_left ..⟩
  have haπ : a ∈ Icc 0 (π/2) := ⟨ha.1.le,by linarith only [ha.2,hx,pi_gt_three]⟩
  refine ⟨n,a,(1/32:ℝ)*(C*a),ρ,hn,ha,by positivity,hρ,fun τ s => ?_⟩
  refine test_compare (Surface.strip τ) haπ hρ' 1 s n fun u hu b hb => ?_
  apply hclose τ u hu (exp x*b) ?_ a haA s n
  refine ⟨?_,?_⟩
  · rw [show exp x/32 = exp x*(1/32) by ring]
    exact mul_le_mul_of_nonneg_left hb.1 (exp_pos x).le
  have h := mul_le_mul hx hb.2 (by linarith only [hb.1]) (by norm_num : (0:ℝ) ≤ 1/16)
  linarith only [h,pi_gt_three]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Recover
end
