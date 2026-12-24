module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Window.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Region.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Window.Cancel
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Bound.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Position.Visit

/-! The reciprocal weights cancel the small entrance signal. This step
is common to both comparisons in ratio/arm.md (3) and (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Step

open MeasureTheory StatisticalMechanics
open Bridge (background)
open Bridge.Arm (IsVisit)
open Region (InCone)
open Window (columnFactor pointFactor)

variable {β : ℝ} [IsBoundaryPhase β] {ν : ProbabilityMeasure (SpinConfiguration 2)} {P : Site → ℝ}
  {θ a c d e q : ℝ} {u v : ℕ}

/-- A second-moment estimate for the directed kernel with a fixed pair
of background charges. Only the initial row at zero is needed here. -/
def WindowBound (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∀ y x : Site, Bridge.Window.Weighted (background ν y) 0 x

theorem cone_one_norm {z : Site} (hz : InCone θ u z) (hθ : θ ≤ 1/100) :
    (∑ i, (z i).natAbs) ≤ u := by
  have he (i : Fin 3) : ((z i).natAbs : ℝ) ≤ (u:ℝ)/4 := by
    have h := (norm_le_pi_norm z i).trans (hz.norm_upper hθ)
    rwa [Int.norm_eq_abs,← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast] at h
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_sum]
  rw [Nat.cast_ofNat] at hsum
  linarith only [hsum,Nat.cast_nonneg (α := ℝ) u]

def gain (a c d e : ℝ) : ℝ :=
  min (d / (2 * pointFactor)) (c*e / (8 * columnFactor a d * (1+1/d)))

theorem gain_pos (ha : 0 < a) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) :
    0 < gain a c d e := by
  have hp := Window.pointFactor_pos
  have hk := Window.columnFactor_pos ha hd
  unfold gain
  positivity

theorem window_gain (hν : IsFreeBoundaryState β ν) (hp : IsVisit β P)
    (hw : WindowBound ν) (hθ : θ ≤ 1/100)
    (ha : 0 < a) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hq : 0 ≤ q) (hq₁ : q ≤ 1) (hu : 0 < u) (huv : u ≤ v)
    (hg : a * boxDensity ν v ≤ axial ν v) {x y : Site}
    (hx : (v:ℝ) ≤ ‖x‖) (hy : (v:ℝ) ≤ ‖y‖) (hyl : d * axial ν v ≤ twoPoint ν y)
    {S : Finset Site} (hcard : c * (u:ℝ)^3 ≤ S.card)
    (hs : ∀ z ∈ S, InCone θ u z)
    (hbound : e * q * S.card * axial ν v ≤ ∑ z ∈ S, background ν y z x) :
    gain a c d e * q * visitRatio ν P u ≤ axialRatio ν P v := by
  have hv := axial_pos hν v
  have hX := boxSum_pos hν u
  have hK := Window.columnFactor_pos ha hd
  have hP := hp.pos (Pi.single 0 (u:ℤ))
  have hQ := visitRatio_pos hν hp.pos hu
  by_cases h : axialRatio ν P v ≤ d / (2 * pointFactor) * visitRatio ν P u
  · have hn (i j : Site) : 0 ≤ background ν y i j := by
      rw [free_unique hν free_boundary]
      exact Bridge.background_nonneg beta_pos y i j
    have hs' (z) (hz : z ∈ S) := And.intro (hs z hz).norm_lower ((hs z hz).norm_upper hθ)
    have hlow (z) (hz : z ∈ S) := Window.signal_lower hν hp hu hd hyl
      (hp.le_axis hy) (hs z hz).norm_lower (hp.axis_le (cone_one_norm (hs z hz) hθ)) h
    have hcol (w) (hw : w ∈ S) := Window.column_upper hν hu huv ha hd hg hy hyl hs' hw
    have hcanc := (hw y x).cancel hn S (half_pos hP) (mul_pos hK hX).le hlow hcol
    have hh := Window.signal_upper hν hp hd hyl (hp.le_axis hy) hx (hp.le_axis hx)
    have hmain := (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard
        (mul_nonneg he.le hq)) hv.le).trans hbound) (half_pos hP).le).trans
      (hcanc.trans (mul_le_mul_of_nonneg_left hh (by positivity)))
    have hg' : gain a c d e ≤ c*e / (8 * columnFactor a d * (1+1/d)) := min_le_right _ _
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hg' hq) hQ.le).trans ?_
    unfold visitRatio boxDensity axialRatio
    have h₁ : 0 < 1+1/d := by positivity
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_div_eq_mul_div]
    field_simp at hmain ⊢
    linarith only [hmain]
  · have hg' : gain a c d e ≤ d / (2 * pointFactor) := min_le_left _ _
    exact (mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (gain_pos ha hc hd he).le hq₁).trans hg') hQ.le).trans
      (le_of_not_ge h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Step
end
