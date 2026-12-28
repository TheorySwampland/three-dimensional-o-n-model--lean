module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Outward

/-! Propagation of a weighted estimate from an intermediate wall to
any larger one. The support condition concerns only the intermediate
wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport

open Cumulant Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {R m l k j : ℕ}
  {H c C a b d : ℝ} {F : Observable}

def loss (c C : ℝ) : ℝ := max c C * slack

theorem loss_pos (C : ℝ) (hc : 0 < c) : 0 < loss c C :=
  mul_pos (hc.trans_le (le_max_left ..)) slack_pos

private theorem scale_out (hC : 0 < C) (hH : 0 ≤ H) (ha : 0 ≤ a)
    (hd : 0 ≤ d) (hb : a * b ≤ slack * d)
    (hs : prediction F m ≤ C * a * prediction F l) (hp : prediction F l ≤ H * b) :
    prediction F m ≤ loss c C * H * d := by
  calc
    _ ≤ C * a * (H*b) := hs.trans (mul_le_mul_of_nonneg_left hp (by positivity))
    _ = C * H * (a*b) := by ring
    _ ≤ C * H * (slack*d) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = C * slack * H * d := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right ..) slack_pos.le) hH) hd

theorem Flow.propagate (hf : Flow ν k C) (hν : IsFreeBoundaryState betaChi ν)
    (hC : 0 < C) (hc : 0 < c) (hH : 0 ≤ H)
    (hw : Cost betaChi (box (4*l)) (box l) (cubeWall (4*l)) c)
    (hR : 0 < R) (hl : 0 < l) (hk : k ≤ l) (hm : l ≤ m)
    (hb : IsBoundedObservable F) (hs : DependsOn F (box (l/2) : Set Site))
    (hmode : Mode ν l j F) (hp : prediction F l ≤ H * price ν R l j) :
    prediction F m ≤ loss c C * H * price ν R m j := by
  by_cases h0 : j = 0
  · obtain ⟨h₁,h₂⟩ := hmode.1 h0
    subst j
    simp only [price,signal,↓reduceIte] at hp ⊢
    exact scale_out hC hH (div_nonneg (Unit.p_nonneg ..) (Unit.p_nonneg ..))
      (hot_pos hν ..).le (hot_outward hν hR hl hm)
      (hf.scalar l m hk hm F h₁ hs h₂) hp
  by_cases h1 : j = 1
  · obtain ⟨Y,x,i,hY,hd,hx,rfl⟩ := hmode.2 h1
    subst j
    simp only [price,signal,one_ne_zero,↓reduceIte] at hp ⊢
    exact scale_out hC hH (div_nonneg (magnet_pos hν (hl.trans_le hm)).le
      (magnet_pos hν hl).le) (spin_pos hν hR (hl.trans_le hm)).le
      (spin_outward hν hR hl hm) (hf.vector l m hk hm Y hY hd x hx i) hp
  simp only [price,signal,ite_eq_right h0,ite_eq_right h1,mul_one] at hp ⊢
  have hle : c ≤ loss c C :=
    (le_max_left c C).trans (le_mul_of_one_le_right
      (hc.le.trans (le_max_left ..)) one_le_slack)
  exact (ordinary hc hl hm hw hb hs).trans
    (mul_le_mul hle hp (prediction_nonneg ..) (loss_pos C hc).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport
end
