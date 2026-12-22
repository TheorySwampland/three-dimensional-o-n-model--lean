module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction.Error

/-! Absorb the far tail into the previous rate. Uniformity in the original local variance comes from the strict contraction. -/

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

def tolerance : ℝ := 1/4194304
def charge (A : ℝ) := 256 + 1048576*A

theorem charge_pos {A : ℝ} (hA : 0 < A) : 0 < charge A := by unfold charge; positivity

theorem combine {u v A : ℝ} (hA : 0 < A) (hm : 0 ≤ M) (hc : 0 ≤ C)
    (hl : 0 < l) (hN : 0 < N) (hd : 0 < D) (hU : D ≤ 512*l*N)
    (h₁ : u-v ≤ M*l/D/4)
    (h₂ : v ≤ M*l/(4*D) + 2048*(N:ℝ)*((A*C+tolerance*M)/(N:ℝ)^2)) :
    u ≤ ((3/4)*M+charge A*C)*l/D := by
  have hD : (D:ℝ) ≤ 512*l*N := by exact_mod_cast hU
  have ht : 2048*(N:ℝ)*((A*C+tolerance*M)/(N:ℝ)^2) ≤
      1048576 * (A*C+tolerance*M) * l / D := by
    have he := mul_le_mul_of_nonneg_left hD (show 0 ≤ A*C+tolerance*M by
      unfold tolerance; positivity)
    field_simp
    linarith only [he]
  refine le_trans (show u ≤ M*l/D/4 + (M*l/(4*D) +
    1048576 * (A*C+tolerance*M) * l / D) by linarith only [h₁,h₂,ht]) ?_
  unfold tolerance charge
  field_simp
  linarith only [hc]

theorem choose_grid (hl : 0 < l) (hD : 256*l ≤ D) :
    ∃ N : ℕ, 0 < N ∧ 256*l*N ≤ D ∧ D ≤ 512*l*N := by
  let N := D / (256*l)
  have hp : 0 < 256*l := by omega
  have hn : 0 < N := Nat.div_pos hD hp
  have ht : D < (N+1)*(256*l) := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self N)
  refine ⟨N,hn,Nat.mul_div_le _ _,ht.le.trans ?_⟩
  exact (Nat.mul_le_mul_right _ (by omega : N+1 ≤ 2*N)).trans_eq (by ring)

theorem Rate.improve {A : ℝ} (hc : Rate μ X l M) (h : Family μ r X)
    (hr : 2*r ≤ l) (hl : 0 < l) (hm : 0 ≤ M) (hn : 0 ≤ C)
    (hnear : Cap μ X l C) (hA : 0 < A) (hs : SmallTail A tolerance) :
    Rate μ X l ((3/4)*M+charge A*C) := by
  intro D hd i F hF
  by_cases hD : 256*l ≤ D
  · obtain ⟨N,hN,hd',hu⟩ := choose_grid hl hD
    obtain ⟨j,k,hij,hik,hjk,_⟩ := cube_ordered 1 N F i
    exact combine hA hm hn hl hN (hl.trans_le hd) hu
      (hc.plane_loss h hr hl hm hF hij hik hN hd' hu)
      (hc.far_plane h hr hl hm hn hnear hs hF hij hik hjk hN hd hu)
  refine (hnear.positive h hr hF i (by exact_mod_cast hd : (l:ℤ) ≤ D)).2.trans ?_
  rw [le_div_iff₀ (by exact_mod_cast (hl.trans_le hd))]
  have hu : (D:ℝ) ≤ 256*l := by exact_mod_cast le_of_not_ge hD
  unfold charge
  linarith only [mul_le_mul_of_nonneg_left hu hn,mul_nonneg hm (Nat.cast_nonneg (α := ℝ) l),
    mul_nonneg (mul_nonneg hA.le hn) (Nat.cast_nonneg (α := ℝ) l)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction
end
