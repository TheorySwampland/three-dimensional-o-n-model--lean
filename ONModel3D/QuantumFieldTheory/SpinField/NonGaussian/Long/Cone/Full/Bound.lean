module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Riemann
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Smooth
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Drop.Result

/-! Upper bounds for short legs in every residual graph. The free state is translation invariant, so its values at one site are bounded by a mean over a small window. Both bounds hold at all sites and for all centres at once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full

open MeasureTheory Filter StatisticalMechanics
open Bridge Threshold State State.Arrival Long.Cone.Flow
open Bridge.Chain.Lattice (vertex vertex_box vertex_nonneg vertex_triangle)
open Harmonic (Limit.Joint)
open Height.Wave (Space)
open scoped Topology
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η r s t α : ℝ} {v : ℕ → ℕ} {n : ℕ}
  {f g w : Space → ℝ} {Λ : Finset Site} {q : ↥Λ → ℝ} {U : Space → ℝ} {𝒰 : Filter ℕ}

open StatisticalMechanics.PhaseDiagram in
theorem vertex_shift (hν : IsFreeBoundaryState betaChi ν) (o a b x : Site) :
    vertex ν (o+a) (o+b) (o+x) = vertex ν a b x := by
  have hp (i : Site) : Continuous fun σ : SpinConfiguration 2 => XY.point (σ i) :=
    XY.point.continuous.comp (continuous_apply i)
  have h := integral_translate o ν (XY.continuous_re.comp
    (((hp a).mul (hp b)).div' ((hp x).pow 2)))
  rw [(translationInvariant_iff _).mp (state_of_free hν).stationary o] at h
  exact h.symm

open StatisticalMechanics.PhaseDiagram in
/-- The square of the leg bounds the second harmonic, so the amplitude vanishes. -/
theorem amplitude_zero (hν : IsFreeBoundaryState betaChi ν) :
    Tendsto (fun n : ℕ => Qualification.amplitude ν n) atTop (𝓝 0) := by
  have ha := Qualification.axial_tendsto_zero hν
  have hk (n : ℕ) : Charge.axial ν n ≤ 2 * axial ν n^2 := by
    let a : Site := Pi.single 0 (n:ℤ)
    have h := vertex_triangle hν a a 0 0
    have h₁ : vertex ν a a 0 = Charge.axial ν n := by
      rw [vertex,← sq,← div_pow]
      rfl
    have h₂ : vertex ν a 0 0 = axial ν n := by
      rw [vertex,show XY.evaluation a * XY.evaluation 0 / XY.evaluation 0^2 =
        XY.evaluation a / XY.evaluation 0 by rw [sq,mul_div_mul_right_eq_div],
        Dipole.corr_dipole hν,sub_zero]
      rfl
    have h₃ : twoPoint ν 0 = 1 := by
      rw [← sub_self (0:Site),← Dipole.corr_dipole hν,div_self',Dipole.corr]
      simp [XY.re]
    rw [h₁,h₂,sub_self,sub_zero,h₃,mul_one] at h
    exact h.trans_eq (by change axial ν n * axial ν n + axial ν n * axial ν n = _; ring)
  refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun n => Real.sqrt_le_sqrt (hk n)) ?_
  have h := ((ha.pow 2).const_mul 2).sqrt
  simpa using h

/-- A nonnegative function of displacements, summed over a box from one of its sites. -/
theorem sum_move {F : Site → ℝ} {T : Finset Site} (hF : ∀ x, 0 ≤ F x) (hT : ∀ x ∉ T, F x = 0)
    (x : Site) : ∑ y : ↥Λ, F (y.val-x) ≤ ∑ z ∈ T, F z := by
  classical
  have h₁ : ∑ y : ↥Λ, F (y.val-x) = ∑ z ∈ Finset.univ.image (fun y : ↥Λ => y.val-x), F z :=
    (Finset.sum_image fun _ _ _ _ h => Subtype.ext (sub_left_inj.mp h)).symm
  rw [h₁,← Finset.sum_filter_add_sum_filter_not _ (· ∈ T),
    Finset.sum_eq_zero (s := Finset.filter (· ∉ T) _) fun z hz => hT z (Finset.mem_filter.mp hz).2,add_zero]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => (Finset.mem_filter.mp hz).2) fun z _ _ => hF z

/-- One short leg in a residual graph. -/
theorem leg_bound (hν : IsFreeBoundaryState betaChi ν) (hq : q ≤ 1) (hg : Window g s) {L : ℕ} (hs : s ≤ L)
    (o : Site) (x : ↥Λ) (h : ∀ y : ↥Λ, f (place n o y.val) ≤ g (place n 0 (y.val-x.val))) :
    ∑ b, f (place n o b.val) * response (freeGraph betaChi_pos.le Λ) q b x ≤
      ∑ z ∈ box (L*2^n), g (place n 0 z) * twoPoint ν z := by
  refine le_trans (Finset.sum_le_sum fun b _ => ?_)
    (sum_move (Λ := Λ) (F := fun z => g (place n 0 z) * twoPoint ν z)
      (fun z => mul_nonneg (hg.nonneg _) (twoPoint_nonneg hν z))
      (fun z hz => by rw [box_zero hg hs hz,zero_mul]) x.val)
  rw [response_comm]
  exact (mul_le_mul_of_nonneg_right (h b) (response_nonneg ..)).trans
    (mul_le_mul_of_nonneg_left (response_le_twoPoint hν hq x b) (hg.nonneg _))

/-- A marked short pair in a residual graph. -/
theorem pair_bound (hν : IsFreeBoundaryState betaChi ν) (hq₀ : 0 ≤ q) (hq : q ≤ 1) (hf : ∀ x, 0 ≤ f x)
    (hg : Window g s) {L : ℕ} (hs : s ≤ L) (o : Site) (x : ↥Λ)
    (h : ∀ y : ↥Λ, f (place n o y.val) ≤ g (place n 0 (y.val-x.val))) :
    ∑ b, ∑ c, f (place n o b.val) * f (place n o c.val) *
        pairResponse (freeGraph betaChi_pos.le Λ) q b c x ≤
      ∑ y ∈ box (L*2^n), ∑ z ∈ box (L*2^n), g (place n 0 y) * g (place n 0 z) * vertex ν y z 0 := by
  let F (y z : Site) := g (place n 0 y) * g (place n 0 z) * vertex ν y z 0
  have hF (y z : Site) : 0 ≤ F y z := mul_nonneg (mul_nonneg (hg.nonneg _) (hg.nonneg _)) (vertex_nonneg hν ..)
  have h₁ (b c : ↥Λ) : f (place n o b.val) * f (place n o c.val) *
      pairResponse (freeGraph betaChi_pos.le Λ) q b c x ≤ F (b.val-x.val) (c.val-x.val) := by
    have hv : pairResponse (freeGraph betaChi_pos.le Λ) q b c x ≤ vertex ν (b.val-x.val) (c.val-x.val) 0 := by
      refine (pairResponse_mono _ hq₀ hq b c x).trans ((vertex_box hν b c x).trans_eq ?_)
      rw [← vertex_shift hν x.val (b.val-x.val),add_sub_cancel,add_sub_cancel,add_zero]
    exact mul_le_mul (mul_le_mul (h b) (h c) (hf _) (hg.nonneg _)) hv (pairResponse_nonneg _ hq₀ ..)
      (mul_nonneg (hg.nonneg _) (hg.nonneg _))
  calc
    _ ≤ ∑ b : ↥Λ, ∑ c : ↥Λ, F (b.val-x.val) (c.val-x.val) :=
      Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => h₁ b c
    _ ≤ ∑ b : ↥Λ, ∑ z ∈ box (L*2^n), F (b.val-x.val) z := Finset.sum_le_sum fun b _ =>
      sum_move (hF _) (fun z hz => by simp only [F,box_zero hg hs hz,mul_zero,zero_mul]) x.val
    _ ≤ _ := sum_move (F := fun y => ∑ z ∈ box (L*2^n), F y z) (fun y => Finset.sum_nonneg fun z _ => hF y z)
      (fun y hy => Finset.sum_eq_zero fun z _ => by simp only [F,box_zero hg hs hy,zero_mul]) x.val

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full
end
