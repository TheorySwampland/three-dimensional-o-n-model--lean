module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Multiplier.Cut

/-! A restriction annihilating a cyclic vector and commuting with its
operators vanishes. On a finite measure space its support is null. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product

open MeasureTheory

theorem vanish_of_cyclic {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Ω : H) (A : Set (H →L[ℂ] H)) (hc : Dense (Set.range (fun T : A => T.val Ω)))
    (R : H →L[ℂ] H) (ha : ∀ T ∈ A, Commute T R) (hΩ : R Ω = 0) : R = 0 := by
  apply DFunLike.coe_injective
  change (R : H → H) = (fun _ => 0)
  refine DenseRange.equalizer hc R.continuous continuous_const ?_
  funext T
  change R (T.val Ω) = 0
  have h := DFunLike.congr_fun (ha T.val T.property).eq Ω
  change T.val (R Ω) = R (T.val Ω) at h
  rw [hΩ, map_zero] at h
  exact h.symm

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

private theorem cut_zero_at (s : Set X) (hs : MeasurableSet s) (x : Lp ℂ 2 μ)
    (h : ∀ᵐ ω ∂μ, ω ∈ s → x ω = 0) : cut μ s hs x = 0 := by
  apply Lp.ext
  filter_upwards [cut_ae μ s hs x, Lp.coeFn_zero ℂ 2 μ, h] with ω hcut hzero hx
  rw [hcut, hzero]
  by_cases hw : ω ∈ s <;> simp [hw, hx]

variable [IsFiniteMeasure μ]

theorem cut_null (s : Set X) (hs : MeasurableSet s) : cut μ s hs = 0 ↔ μ s = 0 := by
  constructor
  · intro he
    let x : Lp ℂ 2 μ := Lp.const 2 μ 1
    have hx : ⇑(cut μ s hs x) =ᵐ[μ] (0 : X → ℂ) := by
      rw [he, zero_apply]
      exact Lp.coeFn_zero ℂ 2 μ
    have hpoint : ∀ᵐ ω ∂μ, ω ∉ s := by
      filter_upwards [cut_ae μ s hs x, Lp.coeFn_const 2 μ (1 : ℂ), hx] with ω hcut hone hzero
      intro hw
      rw [Set.indicator_of_mem hw, hone] at hcut
      exact one_ne_zero (hcut.symm.trans hzero)
    simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hpoint
  · intro h
    have hpoint : ∀ᵐ ω ∂μ, ω ∉ s :=
      ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using h)
    ext1 x
    exact cut_zero_at μ s hs x (hpoint.mono fun _ hnot hmem => (hnot hmem).elim)

theorem null_of_cyclic (Ω : Lp ℂ 2 μ) (A : Set (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ))
    (hc : Dense (Set.range (fun T : A => T.val Ω))) (s : Set X) (hs : MeasurableSet s)
    (ha : ∀ T ∈ A, Commute T (cut μ s hs)) (hΩ : ∀ᵐ ω ∂μ, ω ∈ s → Ω ω = 0) : μ s = 0 :=
  (cut_null μ s hs).mp
    (vanish_of_cyclic Ω A hc (cut μ s hs) ha (cut_zero_at μ s hs Ω hΩ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product
end
