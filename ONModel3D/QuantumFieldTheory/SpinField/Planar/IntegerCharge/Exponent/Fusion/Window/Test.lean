module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Window.Local
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Radial.Bump

/-! Each test determines the support of one leg. Dilation moves the
two supports by the same scale and preserves their separate masses. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window

open Critical Scaling QFTInfra.Foundation
open Estimate (Pair)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (IsUnitBumpAt unitBumpTest isUnitBumpAt_unitBumpTest)
open scoped Topology

variable {Y : Tests} {E : Set Pair}

theorem Good.shrink (hy : Good Y) (s : Spacing) : Good (shrink Y s) :=
  fun i => (hy i).localize 0 s

theorem region_compact (hy : Good Y) : IsCompact (region Y) :=
  (hy 0).1.isCompact.prod (hy 1).1.isCompact

private theorem support_shrink (Y : Tests) (s : Spacing) (i : Fin 2) :
    tsupport ⇑(shrink Y s i) ⊆ (fun x => s.val⁻¹ • x) ⁻¹' tsupport ⇑(Y i) := by
  refine closure_minimal ?_ ((isClosed_tsupport _).preimage (continuous_const_smul _))
  intro x hx
  apply subset_tsupport
  intro he
  apply hx
  change Y i (s.val⁻¹ • x) = 0 at he
  rw [shrink, localize_apply, sub_zero, he, mul_zero]

theorem region_shrink (Y : Tests) (s : Spacing) :
    region (shrink Y s) ⊆ (fun x : Pair => s.val • x) '' region Y := by
  intro x hx
  exact ⟨s.val⁻¹ • x, ⟨support_shrink Y s 0 hx.1, support_shrink Y s 1 hx.2⟩,
    smul_inv_smul₀ s.property.ne' _⟩

theorem patch (x : Pair) (h : E ∈ 𝓝 x) : ∃ Y : Tests, Good Y ∧ region Y ⊆ E := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp h
  let c : Fin 2 → Point 2 := ![x.1, x.2]
  let Y : Tests := fun i => unitBumpTest (c i) (r/2) (half_pos hr)
  have hb (i : Fin 2) : IsUnitBumpAt (Y i) (c i) (r/2) :=
    isUnitBumpAt_unitBumpTest _ _ _
  refine ⟨Y, fun i => ⟨(hb i).hasCompactSupport, (hb i).nonneg, (hb i).mass⟩, ?_⟩
  have near (i : Fin 2) {a : Point 2} (ha : a ∈ tsupport ⇑(Y i)) : dist a (c i) < r :=
    (Metric.mem_closedBall.mp
      (closure_minimal (hb i).support Metric.isClosed_closedBall ha)).trans_lt (half_lt_self hr)
  intro y hy
  apply hsub
  rw [Metric.mem_ball, Prod.dist_eq]
  exact max_lt (near 0 hy.1) (near 1 hy.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window
