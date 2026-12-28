module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Family.Center

/-! # Remote prediction cost and pointwise exterior decay -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Infinity

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

open QFTInfra.LatticeMaximalCorrelation (shift)
open Shell.Visitor (Schedule physical)
open Visitor (field unitShell)
open Construction.Mesh.Grid (centered)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {m : ℕ} {n : ℕ → ℕ} {Y : Fin m → PointSource n} {y : Config 2 m}
    {R : ℕ → ℕ+} {Δ B C : ℝ} {F : Tensor → Point 2 → ℝ}

variable {q D r U E : ℝ} {X : ℕ → Observable} {k : ℕ} {A : Tensor} {u : Point 2}

theorem remote_reduced (hc : Compact.ProductControl ν D) (hD : 0 < D)
    (hn : Tendsto n atTop atTop) (hq : 1 < q) (hC : 0 < C) (hk : 0 < k)
    (hg : Gain ν q C k) (hp : Priced n X) :
    ∃ U : ℝ, 0 < U ∧ ∀ᶠ d in atTop, Remote n (fun j => reduced ν (X j)) d q U := by
  obtain ⟨R,U,hR,hU,hu⟩ := hp
  let A := C * (2*R)^q * ((1+D) * U)
  refine ⟨A, by unfold A; positivity, ?_⟩
  filter_upwards [eventually_gt_atTop ((k:ℝ)*R),eventually_gt_atTop (0:ℝ)] with d hk' hd
  have ht := fraction_grows hn hR
  filter_upwards [hu,ht.eventually hg,ht.eventually_ge_atTop 2,scale_step hn hR hd hk']
    with j hj hg' hr hratio
  obtain ⟨hb,hs,hb'⟩ := hj
  have hi := reduced_invariant ν (show IsCylinderProbe (X j) from ⟨hb,_,hs⟩)
  have hz := reduced_mean ν hb
  have hY := reduced_support ν hs
  have hv := reduced_bounded ν hb
  refine ⟨hv,dependsOn_box_mono ((Nat.le_mul_of_pos_left _ hk).trans hratio.1) hY,
    (hg' _ hv hY hi hz _ hratio.1).trans ?_⟩
  have hq' : 0 ≤ q := by linarith
  have hf := Real.rpow_le_rpow (by positivity) hratio.2 hq'
  have hm := (reduced_price hc hD hr hb hs).trans (mul_le_mul_of_nonneg_left hb' (by positivity))
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hf hC.le) hm (prediction_nonneg ..)
    (by positivity)).trans_eq ?_
  rw [Real.div_rpow (by positivity) hd.le,Real.rpow_neg hd.le]
  unfold A
  ring

theorem scheduled_price (hn : Tendsto n atTop atTop) (hs : Schedule Δ B z (mesh ∘ n) R C)
    (hA : A.IsSymm) (hE : 0 < E) (hb : ∀ i j, |A i j| ≤ E) (hr : 0 < r) :
    ∀ᶠ j in atTop, prediction (physical Δ B z (mesh (n j)) (R j) A) ⌊r*n j⌋₊ ≤
      E * (2*C * r ^ (-(3:ℝ))) := by
  obtain ⟨P,hP,rfl⟩ := Visitor.normalize hA hE.le hb
  filter_upwards [PointSource.stress_power hn hs hP (r+1) r hr (lt_add_one r)] with j hj
  rw [Visitor.physical_smul,prediction_smul,abs_of_pos hE]
  exact mul_le_mul_of_nonneg_left hj hE.le

theorem scheduled_estimate (hν : IsFreeBoundaryState betaChi ν)
    (hn : Tendsto n atTop atTop) (hs : Schedule Δ B z (mesh ∘ n) R C)
    (hc : Compact.ProductControl ν D)
    (hR : Remote n (fun j => reduced ν (X j)) (r/64) q U)
    (hX : ∀ᶠ j in atTop, IsBoundedObservable (X j))
    (hr : 0 < r) (hu : u ∈ unitShell)
    (hA : A.IsSymm) (hE : 0 < E) (hb : ∀ i j, |A i j| ≤ E) :
    ∀ᶠ j in atTop, |pairing ν (X j) (shift (meshSite (n j-1) (r • u))
      (physical Δ B z (mesh (n j)) (R j) A))| ≤
      D^2 * (U * (r/64)^(-q) * (E * (2*C * (r/64)^(-(3:ℝ))))) := by
  have hd : 0 < r/64 := by positivity
  filter_upwards [hR,hX,scheduled_price hn hs hA hE hb hd,
    (PointSource.stress hn hs A).support_fraction hd, shell_gap hn hr hu,
    (fraction_grows hn hd).eventually_ge_atTop 2] with j h₁ h₂ h₃ h₄ h₅ h₆
  rw [reduced_pairing hν h₂ _ _ _ _ _ hA]
  exact two_box hc h₆ h₅ h₁.1 ((PointSource.stress hn hs A).bounded j) h₁.2.1
    (dependsOn_box_mono h₄ ((PointSource.stress hn hs A).support j)) h₁.2.2 h₃

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Infinity
end
