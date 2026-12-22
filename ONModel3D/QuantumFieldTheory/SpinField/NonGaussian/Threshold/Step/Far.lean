module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Step.Window
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Step.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Cone.Result

/-! For distant scales use opposite endpoints on the first coordinate
axis. The denominator of the directed kernel then cancels exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Step

open Filter MeasureTheory StatisticalMechanics
open Bridge (background)
open Bridge.Arm (IsVisit)
open Budget (dyadicLog)
open ArmLoss (Good)
open Region (InCone)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {P : Site → ℝ}
  {θ a d δ : ℝ} {u v : ℕ} {z : Site}

theorem axis_norm (v : ℕ) : ‖(Pi.single 0 (v:ℤ) : Site)‖ = (v:ℝ) := by
  rw [Pi.norm_single,Int.norm_eq_abs,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]

theorem negative_axis_sub (hz : InCone θ u z) (v : ℕ) :
    (v:ℝ) ≤ ‖-(Pi.single 0 (v:ℤ) : Site) - z‖ := by
  have he := norm_le_pi_norm (-(Pi.single 0 (v:ℤ) : Site) - z) 0
  rw [Int.norm_eq_abs,Pi.sub_apply,Pi.neg_apply,Pi.single_eq_same,Int.cast_sub,
    Int.cast_neg,Int.cast_natCast] at he
  exact le_trans (by linarith only [hz.1,Nat.cast_nonneg (α := ℝ) u])
    ((neg_le_abs _).trans he)

theorem far_point (hν : IsFreeBoundaryState betaChi ν)
    (hz : InCone θ u z) (v : ℕ) :
    twoPoint ν (Pi.single 0 (v:ℤ) - z) - axial ν v ≤
      background ν (-(Pi.single 0 (v:ℤ))) z (Pi.single 0 (v:ℤ)) := by
  let x : Site := Pi.single 0 (v:ℤ)
  have ht : twoPoint ν (x-z) - twoPoint ν x * twoPoint ν (-x-z) / twoPoint ν (-x) ≤
      background ν (-x) z x := by
    rw [free_unique hν free_at_chi]
    exact Bridge.background_determinant betaChi_pos (-x) z x
  rw [twoPoint_neg hν x,mul_div_cancel_left₀ _ (twoPoint_pos hν x).ne'] at ht
  exact (sub_le_sub_left (twoPoint_le_axial_of_norm hν (negative_axis_sub hz v)) _).trans ht

theorem far_sum {S : Finset Site} (hν : IsFreeBoundaryState betaChi ν)
    (hs : ∀ z ∈ S, InCone θ u z)
    (hcone : ∀ z : Site, InCone θ u z →
      d * ((u:ℝ)/v) * axial ν v ≤ twoPoint ν (Pi.single 0 (v:ℤ) - z) - axial ν v) :
    d * ((u:ℝ)/v) * S.card * axial ν v ≤
      ∑ z ∈ S, background ν (-(Pi.single 0 (v:ℤ))) z (Pi.single 0 (v:ℤ)) := by
  have h := Finset.sum_le_sum (s := S) fun z hz =>
    (hcone z (hs z hz)).trans (far_point hν (hs z hz) v)
  rw [Finset.sum_const,nsmul_eq_mul] at h
  exact le_trans (le_of_eq (by ring)) h

theorem density_lower (hν : IsFreeBoundaryState betaChi ν)
    (hv : a * boxDensity ν v ≤ axial ν (2*v)) : a * boxDensity ν v ≤ axial ν v :=
  hv.trans (axial_antitone hν (by omega))

theorem far (hν : IsFreeBoundaryState betaChi ν) (hp : IsVisit betaChi P)
    (hw : WindowBound ν) (hδ : 0 < δ) :
    ∃ k : ℝ, 0 < k ∧ ∃ A : ℕ, ∀ i j : ℕ, A ≤ i → i < j →
      Good (dyadicLog (boxSum ν)) δ j →
        k * ((↑(2^i : ℕ) : ℝ) / ↑(2^j : ℕ)) * visitRatio ν P (2^i) ≤ axialRatio ν P (2^j) := by
  obtain ⟨a,ha,hg⟩ := axial_lower_good hν hδ 2
  obtain ⟨θ,hθ,hθ',d,hd,hcone⟩ := Cone.comparison hν ha
  obtain ⟨c,hc,hvol⟩ := Region.cone_volume hθ hθ'
  have ht : Tendsto (fun n : ℕ => (2:ℕ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  obtain ⟨A,hA⟩ := eventually_atTop.mp (ht.eventually (hvol.and hcone))
  refine ⟨gain a c 1 d,gain_pos ha hc zero_lt_one hd,A,?_⟩
  intro i j hi hij hj
  let u := (2:ℕ)^i
  let v := (2:ℕ)^j
  have huv : u ≤ v := Nat.pow_le_pow_right (by decide) hij.le
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < v := hu.trans_le huv
  obtain ⟨S,hcard,hs⟩ := (hA i hi).1
  have H := (hA j (hi.trans hij.le)).2 (hg j hj) u hu huv
  let x : Site := Pi.single 0 (v:ℤ)
  have hy : 1 * axial ν v ≤ twoPoint ν (-x) := by rw [one_mul,twoPoint_neg hν]; exact le_rfl
  exact window_gain hν hp hw hθ' ha hc zero_lt_one hd
    (div_nonneg (Nat.cast_nonneg u) (Nat.cast_nonneg v))
    ((div_le_one (Nat.cast_pos.mpr hv)).mpr (Nat.cast_le.mpr huv)) hu huv
    (density_lower hν (hg j hj)) (axis_norm v).ge
    (by rw [norm_neg,axis_norm]) hy hcard hs
    (far_sum hν hs fun z hz => (H z hz).1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Step
end
