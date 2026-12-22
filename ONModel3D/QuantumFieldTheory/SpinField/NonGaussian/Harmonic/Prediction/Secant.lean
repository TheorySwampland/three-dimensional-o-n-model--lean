module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction.Average

/-! Sum normal drops up to four times the requested displacement. Averaging only decreases the terminal reflected covariance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction

open MeasureTheory ProbabilityTheory QFTInfra.LatticeMaximalCorrelation
open QFTInfra.LatticeMaximalCorrelation.Normal (axis diag)
open Filter
open scoped Topology
variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
    [IsProbabilityMeasure μ] {F G H : Configuration S → ℝ} {n : QFTInfra.LatticeMaximalCorrelation.Normal}
    {a b x y z : QFTInfra.LatticeMaximalCorrelation.Site}
    {d r l J t N D : ℕ} {i j k : Fin 3} {M C K : ℝ}
    {X : QFTInfra.LatticeMaximalCorrelation.Site → (Configuration S → ℝ) → Prop}

theorem accumulated (hμ : IsReflectionPositiveState μ) (hF : Slab μ n l F) (m : ℕ) :
    n.reflectedCov μ l F - n.reflectedCov μ ((m+1:ℤ)*l) F ≤
      (m:ℝ) * (n.reflectedCov μ l F - n.reflectedCov μ (2*l) F) := by
  let f (m : ℕ) := n.reflectedCov μ ((m+1:ℤ)*l) F
  have ha : Antitone (fun t : ℕ => f t - f (t+1)) := by
    refine antitone_nat_of_succ_le fun t => ?_
    have hs := hF.reflected_midpoint hμ (((t:ℤ)+2)*l) l (by
      linarith only [mul_nonneg (Int.natCast_nonneg t) (Int.natCast_nonneg l)])
    rw [show ((t:ℤ)+2)*l-l = (t+1)*l by ring,
      show ((t:ℤ)+2)*l+l = (t+3)*l by ring] at hs
    simp only [f,Nat.cast_add,Nat.cast_one]
    rw [show (t:ℤ)+1+1+1 = t+3 by ring,show (t:ℤ)+1+1 = t+2 by ring]
    linarith only [hs]
  have hh : f 0 - f m ≤ (m:ℝ) * (f 0 - f 1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hm : f m - f (m+1) ≤ f 0 - f 1 := ha (Nat.zero_le m)
      rw [Nat.cast_succ]
      linarith only [ih,hm]
  simpa only [f,Nat.cast_zero,Nat.cast_one,zero_add,one_mul,one_add_one_eq_two] using hh

theorem Rate.far_plane {A ε : ℝ} (hc : Rate μ X l M) (h : Family μ r X)
    (hr : 2*r ≤ l) (hl : 0 < l) (hm : 0 ≤ M) (hn : 0 ≤ C) (hnear : Cap μ X l C)
    (hs : SmallTail A ε) (hF : X 0 F) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hN : 0 < N) (hD : l ≤ D) (hU : D ≤ 512*l*N) :
    (axis i).reflectedCov μ D (plane l N j k F) ≤
      M*l/(4*D) + 2048*(N:ℝ)*((A*C+ε*M)/(N:ℝ)^2) := by
  let u := axis i
  have ha := (h.localize hF).slab u hr
  have hg := slab_plane h.reflection ha hij hik N
  have hh := accumulated h.reflection hg (2048*N)
  push_cast at hh
  have hd : (l:ℤ) ≤ 4*D := by omega
  have hu : 4*(D:ℤ) ≤ (2048*(N:ℤ)+1:ℤ)*l := by
    have h₀ : 4*D ≤ (2048*N+1)*l :=
      (Nat.mul_le_mul_left 4 hU).trans (by nlinarith)
    exact_mod_cast h₀
  have he := u.reflectedCov_antitone h.reflection hg hd hu
  have hf := u.reflectedCov_antitone h.reflection hg le_rfl (by exact_mod_cast hD : (l:ℤ) ≤ D)
  have ht := ((ha.tangent h.reflection (step_zero l hik) N).tangent_contraction h.reflection hd
    (step_zero l hij) hN).trans (ha.tangent_contraction h.reflection hd (step_zero l hik) hN)
  have hb := hc (4*D) (by omega) i F hF
  push_cast at hb
  have hx := mul_le_mul_of_nonneg_left (hc.plane_drop h hr hl hm hn hnear hs hF hij hik hjk hN)
    (by positivity : 0 ≤ 2048*(N:ℝ))
  change u.reflectedCov μ (4*D) (plane l N j k F) ≤ u.reflectedCov μ (4*D) F at ht
  linarith only [hh,he,hf,ht,hb,hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction
end
