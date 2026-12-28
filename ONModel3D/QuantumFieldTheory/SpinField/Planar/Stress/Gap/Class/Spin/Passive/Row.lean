module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Select

/-!
# Shrinking rows with a magnetic color

A charge surrounding a single spin retains that spin's color.
The wall transfer and the diagonal choice of the sampling radius
need only bounded observables. Keep these hypotheses explicit so
the result applies to a single magnetic leg.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin.Passive

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a p u : ℝ}
    {n : ℕ → ℕ} {m : ℕ} {Q : Tests}

open Tower (TransferAt weighted_le exists_transfer Fades accuracy accuracy_pos accuracy_zero
  choose_rows)
open Shell (mirror)

variable {C B R : ℝ} {j : ℕ} {X : Observable} {V : PointSource n}
  {F : ℝ → ℕ → Observable}

structure Row (ν : ProbabilityMeasure (SpinConfiguration 2)) (p B R : ℝ)
    (n : ℕ) (X : Observable) (r : ℕ) : Prop where
  bounded : IsBoundedObservable X
  support : DependsOn X (box r : Set Site)
  initial : prediction X r ≤ B * ((mesh n).val * r) ^ (-p)
  mirror : ∀ k : ℕ, 2 * r ≤ k → (mesh n).val * k ≤ R →
    Shell.mirror ν X k ≤ B * ((mesh n).val * k) ^ (-p)

theorem Row.wall {r : ℕ} (h : Row ν p B R j X r) (hB : 0 < B) (hC : 0 < C) (hr : 0 < r)
    (ht : TransferAt ν (max 0 p) C r) {L : ℕ} (hL : 2*r ≤ L) (hL' : (mesh j).val * L ≤ R) :
    prediction X L ≤ (C * (B+B)) * ((mesh j).val * L) ^ (-p) := by
  have hs : r ≤ L := by omega
  have hp := (mesh j).property
  refine ht.bound hC hB (le_max_right ..) hr hL h.bounded h.support ?_ ?_
  · exact weighted_le (le_max_right ..) hB.le (mul_pos hp (Nat.cast_pos.mpr hr))
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs) hp.le) h.initial
  · exact fun k hk hk' => h.mirror k hk ((mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr hk') hp.le).trans hL')

theorem degree_of_rows (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hB : 0 < B) (hR : 0 < R)
    (hr : Tendsto V.r atTop atTop)
    (h : ∀ᶠ j in atTop, Row ν p B R (n j) (V.X j) (V.r j)) : V.Degree p := by
  obtain ⟨C, hC, hc⟩ := exists_transfer hν ht (le_max_left 0 p)
  let D := C * (B+B)
  refine ⟨D + 1, by unfold D; positivity, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hR] with u hu
  have hL := PointSource.fraction_limit hn hu.1
  have h₁ := (hL.rpow_const (p := -p) (Or.inl hu.1.ne')).const_mul D
  have hl := (V.support_vanishes hn).const_mul 2
  rw [mul_zero] at hl
  filter_upwards [h, hr.eventually hc, hr.eventually_gt_atTop 0, hL.eventually_le_const hu.2,
    hl.eventually_lt hL hu.1, h₁.eventually_le_const
      (mul_lt_mul_of_pos_right (lt_add_one D) (Real.rpow_pos_of_pos hu.1 (-p)))]
    with j hj ht' hr' h₃ h₄ h₅
  refine (hj.wall hB hC hr' ht' (L := ⌊u * n j⌋₊) ?_ h₃).trans h₅
  apply (Nat.cast_le (α := ℝ)).mp
  apply (mul_le_mul_iff_right₀ (mesh (n j)).property).mp
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_left_comm]
  exact h₄.le

variable {r : ℝ → ℕ → ℕ}

structure Approximation (ν : ProbabilityMeasure (SpinConfiguration 2))
    (n : ℕ → ℕ) (p B R : ℝ) (F : ℝ → ℕ → Observable) (r : ℝ → ℕ → ℕ) : Prop where
  constant : 0 < B
  extent : 0 < R
  row : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ j in atTop, Row ν p B R (n j) (F t j) (r t j)
  large : ∀ᶠ t in 𝓝[>] (0 : ℝ), Tendsto (r t) atTop atTop
  small : ∀ k : ℕ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ j in atTop, k * r t j ≤ n j

theorem source_of_rows (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hB : 0 < B) (hR : 0 < R)
    {X : ℕ → Observable} {s : ℕ → ℕ}
    (hr : Tendsto s atTop atTop) (hs : ∀ k : ℕ, ∀ᶠ j in atTop, k * s j ≤ n j)
    (h : ∀ᶠ j in atTop, Row ν p B R (n j) (X j) (s j)) :
    ∃ V : PointSource n, V.Degree p ∧ V.X =ᶠ[atTop] X := by
  classical
  let Y : ℕ → Observable := fun j => if Row ν p B R (n j) (X j) (s j) then X j else 0
  have he : Y =ᶠ[atTop] X := h.mono fun _ hj => ite_eq_left hj
  have hy (j : ℕ) : IsBoundedObservable (Y j) ∧ DependsOn (Y j) (box (s j) : Set Site) := by
    unfold Y
    split
    · next hj => exact ⟨hj.bounded, hj.support⟩
    · exact ⟨.of_continuous continuous_const, fun _ _ _ => rfl⟩
  let V : PointSource n := ⟨Y, s, fun j => (hy j).1, fun j => (hy j).2, hs⟩
  refine ⟨V, degree_of_rows hν ht hn hB hR hr ?_, he⟩
  filter_upwards [he, h] with j hj hj'
  change Row _ _ _ _ _ (Y j) (s j)
  rwa [hj]

theorem Approximation.select (h : Approximation ν n p B R F r)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hi : Fades ν Q n F)
    {P : ℕ → ℕ → ℝ → Prop}
    (hp : ∀ m : ℕ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ j in atTop, P m j t) :
    ∃ (V : PointSource n) (m : ℕ → ℕ) (t : ℕ → ℝ), V.Degree p ∧
      V.Invisible ν Q ∧ Tendsto m atTop atTop ∧ Tendsto t atTop (𝓝[>] 0) ∧
      ∀ᶠ j in atTop, V.X j = F (t j) j ∧ P (m j) j (t j) := by
  have he (m : ℕ) : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ j in atTop,
      Row ν p B R (n j) (F t j) (r t j) ∧ m ≤ r t j ∧ m * r t j ≤ n j ∧
      Quiet ν Q m (n j) (F t j) (accuracy m) ∧ P m j t := by
    filter_upwards [h.row, h.large, h.small m, hi m _ (accuracy_pos m), hp m]
      with t h₁ h₂ h₃ h₄ h₅
    exact h₁.and ((h₂.eventually_ge_atTop m).and (h₃.and (h₄.and h₅)))
  obtain ⟨m, t, hm, hzero, hh⟩ := choose_rows he
  have hg : Tendsto (fun j => r (t j) j) atTop atTop :=
    tendsto_atTop_mono' atTop (hh.mono fun _ e => e.2.1) hm
  have hs (k : ℕ) : ∀ᶠ j in atTop, k * r (t j) j ≤ n j := by
    filter_upwards [hh, hm.eventually_ge_atTop k] with j hj hk
    exact (Nat.mul_le_mul_right _ hk).trans hj.2.2.1
  obtain ⟨V, hd, heq⟩ := source_of_rows (X := fun j => F (t j) j)
    hν ht hn h.constant h.extent hg hs (hh.mono fun _ e => e.1)
  refine ⟨V, m, t, hd, ?_, hm, hzero, heq.and (hh.mono fun _ e => e.2.2.2.2)⟩
  intro k d hd'
  filter_upwards [heq, hh, hm.eventually_ge_atTop k,
    (accuracy_zero.comp hm).eventually_le_const hd'] with j hj he' hk hk'
  rw [hj]
  exact he'.2.2.2.1.mono hk hk'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin.Passive
end
