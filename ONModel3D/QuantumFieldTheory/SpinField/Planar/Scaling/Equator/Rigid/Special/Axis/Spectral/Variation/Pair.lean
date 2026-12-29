module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Variation.Path
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Tactic.Linarith

/-! # Uniform continuity of both variation coefficients on bounded paths -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Variation

open MeasureTheory Set

variable {q r : ℝ}

open scoped InnerProductSpace Topology

variable {σ : Measure ℝ} {C : ℝ} {g : ℝ → ℝ}

private abbrev Three := ℝ × ℝ × ℝ

private noncomputable def pair (q : ℝ) (h : σ ≤ ENNReal.ofReal C • weight q) (g : ℝ → ℝ)
    (p : Three × Three) :=
  let X := field q h g p.1.1 p.2.1
  (low q X p.1.2.1 p.2.2.1,high q X p.1.2.1 p.2.2.1 p.1.2.2 p.2.2.2)

private theorem pair_continuous (h : σ ≤ ENNReal.ofReal C • weight q) {δ : ℝ}
    (hc : ∀ a, |a| < δ → ∀ s, ∀ i j, i+j ≤ 2 →
      ContinuousAt (fun p : ℝ × ℝ => field q h g p.1 p.2 i j) (a,s))
    (p : Three × Three) (ha : |p.1.1| < δ) : ContinuousAt (pair q h g) p := by
  let X (x : Three × Three) := field q h g x.1.1 x.2.1
  have hx (i j : ℕ) (hij : i+j ≤ 2) : ContinuousAt (fun x => X x i j) p :=
    (hc _ ha p.2.1 i j hij).comp (x := p) (f := fun y : Three × Three => (y.1.1,y.2.1))
      (by fun_prop)
  have hv : ContinuousAt (fun x : Three × Three => x.1.2.1) p := by fun_prop
  have hw : ContinuousAt (fun x : Three × Three => x.2.2.1) p := by fun_prop
  have ht (i j : ℕ) (hij : i+j ≤ 1) : ContinuousAt
      (fun y : Three × Three => first q (fun a b => X y (i+a) (j+b)) y.1.2.1 y.2.2.1) p := by
    exact (((hw.const_mul q).div_const 2).smul (hx i j (by omega))).add
      ((hv.smul (hx (i+1) j (by omega))).add (hw.smul (hx i (j+1) (by omega))))
  have h₁ : ContinuousAt (fun y : Three × Three => first q (X y) y.1.2.1 y.2.2.1) p := by
    simpa only [Nat.zero_add] using ht 0 0 (by simp)
  have h₂ : ContinuousAt
      (fun y : Three × Three => second q (X y) y.1.2.1 y.2.2.1 y.1.2.2 y.2.2.2) p := by
    have hV : ContinuousAt (fun x : Three × Three => x.1.2.2) p := by fun_prop
    have hW : ContinuousAt (fun x : Three × Three => x.2.2.2) p := by fun_prop
    exact ((((hW.const_mul q).div_const 2).smul (hx 0 0 (by simp))).add
      ((hV.smul (hx 1 0 (by simp))).add (hW.smul (hx 0 1 (by simp))))).add
      ((((hw.const_mul q).div_const 2).smul h₁).add
        ((hv.smul (ht 1 0 (by simp))).add (hw.smul (ht 0 1 (by simp)))))
  have hb := hx 0 0 (by simp)
  exact ((continuousAt_const (y := (2:ℝ))).mul (hb.inner (𝕜 := ℝ) h₁)).prodMk
    (((continuousAt_const (y := (2:ℝ))).mul (h₁.norm.pow 2)).add ((continuousAt_const (y := (2:ℝ))).mul (hb.inner (𝕜 := ℝ) h₂)))

theorem uniform_pair (h : σ ≤ ENNReal.ofReal C • weight q) {δ ε : ℝ} (hδ : 0 < δ)
    (hc : ∀ a, |a| < δ → ∀ s, ∀ i j, i+j ≤ 2 →
      ContinuousAt (fun p : ℝ × ℝ => field q h g p.1 p.2 i j) (a,s))
    (hε : 0 < ε) :
    ∃ r > (0:ℝ), r ≤ δ ∧ ∀ a v V s w W : ℝ, |s| ≤ 1 → |w| ≤ 1 → |W| ≤ 1 →
      |a| < r → |v| < r → |V| < r →
        let X := field q h g a s
        let Y := field q h g 0 s
        |low q X v w - low q Y 0 w| ≤ ε ∧ |high q X v w V W - high q Y 0 w 0 W| ≤ ε := by
  let K := Metric.closedBall (0:Three) (δ/2) ×ˢ Metric.closedBall (0:Three) 1
  have hK : IsCompact K := (isCompact_closedBall ..).prod (isCompact_closedBall ..)
  have hp : ContinuousOn (pair q h g) K := by
    intro p hp
    have hh := hp.1
    rw [Metric.mem_closedBall,Prod.dist_eq] at hh
    exact (pair_continuous h hc p (by
      rw [← Real.norm_eq_abs,← dist_zero_right]; exact (le_max_left ..).trans_lt (hh.trans_lt (half_lt_self hδ)))).continuousWithinAt
  obtain ⟨d,hd,hh⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hp) ε hε
  refine ⟨min (δ/2) d,lt_min (half_pos hδ) hd,
    (min_le_left ..).trans (half_le_self hδ.le),?_⟩
  intro a v V s w W hs hw hW ha hv hV
  have he : dist (a,v,V) (0:Three) < min (δ/2) d := by
    simp only [Prod.dist_eq,Prod.fst_zero,Prod.snd_zero,Real.dist_eq,sub_zero,max_lt_iff]
    exact ⟨ha,hv,hV⟩
  have hx : (s,w,W) ∈ Metric.closedBall (0:Three) 1 := by
    simp only [Metric.mem_closedBall,Prod.dist_eq,Prod.fst_zero,Prod.snd_zero,Real.dist_eq,
      sub_zero,max_le_iff]
    exact ⟨hs,hw,hW⟩
  have hh' := hh ((a,v,V),(s,w,W)) ⟨(lt_min_iff.mp he).1.le,hx⟩
    (0,(s,w,W)) ⟨Metric.mem_closedBall_self (half_pos hδ).le,hx⟩
    (by rw [Prod.dist_eq,dist_self]; exact max_lt (lt_min_iff.mp he).2 hd)
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq] at hh'
  exact max_le_iff.mp hh'.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Variation
