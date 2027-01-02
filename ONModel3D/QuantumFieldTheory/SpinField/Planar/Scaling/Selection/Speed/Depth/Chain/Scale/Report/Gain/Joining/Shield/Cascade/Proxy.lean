module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Insert

/-! An inner product may be replaced by a bounded representative in every exterior pairing. Conditional separation allows a new factor to be attached after prediction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade

open Critical NonGaussian Filter MeasureTheory
open Letter.Packet.Field.Annulus (region beyond)
open Recovery.Strong.Magnetic (info)
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
local notation "Φ" => Field 2
open Letter.Packet.Field.Annulus (Local Prediction within band)
open Recovery.Strong.Magnetic (info_mono)
open scoped RealInnerProductSpace

variable {P : FieldLaw 2} {r R : Spacing} {X Y U V Z F : Φ → ℝ}
    {a b η T : ℝ} {j : ℕ}

structure Proxy (P : FieldLaw 2) (r : Spacing) (X U : Φ → ℝ) : Prop where
  source : Local r X
  localize : Local r U
  outer : ∀ Y : Φ → ℝ, Measurable[info (beyond 0 r.val)] Y → (∃ C, ∀ ω, |Y ω| ≤ C) →
    (∫ ω, X ω * Y ω ∂P.toMeasure) = ∫ ω, U ω * Y ω ∂P.toMeasure

theorem Proxy.grow (h : Proxy P r X U) (ht : r.val ≤ R.val) :
    Proxy P R X U := by
  refine ⟨h.source.enlarge ht,h.localize.enlarge ht,fun Y hy => h.outer Y ?_⟩
  exact hy.mono (info_mono (fun _ hz => ht.trans hz)) le_rfl

theorem Proxy.propagate (h : Proxy P r X U) (ht : r.val ≤ R.val)
    (hp : Prediction P R U V)
    (hs : Recovery.Separation.Conditional P (within 0 R.val) (beyond 0 R.val) (band 0 R.val)) :
    Proxy P R X V :=
  ⟨h.source.enlarge ht,hp.local,fun Y hy hb => ((h.grow ht).outer Y hy hb).trans
    (hp.remote h.localize hs Y hy hb).symm⟩

theorem Proxy.attach (h : Proxy P r X U) (ht : r.val ≤ R.val)
    (hf : Local R F) (ho : Measurable[info (beyond 0 r.val)] F)
    (hu : ∀ ω, F ω ∈ Set.Icc (0:ℝ) 1) : Proxy P R (X*F) (U*F) := by
  have hk := h.grow ht
  refine ⟨insert hk.source hf hu,insert hk.localize hf hu,?_⟩
  rintro Y hy ⟨C,hC⟩
  simp only [Pi.mul_apply,mul_assoc]
  have hy' : Measurable[info (beyond 0 r.val)] Y :=
    hy.mono (info_mono (fun _ hz => ht.trans hz)) le_rfl
  refine h.outer (F*Y) (ho.mul hy') ⟨C,fun ω => ?_⟩
  rw [Pi.mul_apply,abs_mul,abs_of_nonneg (hu ω).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hu ω).2).trans (hC ω)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade
end
