module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Guard.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Band

/-! A signed observation can be replaced inside its own region if it pairs equally against every bounded exterior test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Finset Filter MeasureTheory
open Critical Reference
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Letter.Packet.Field.Annulus (band within beyond pair)
open Recovery.Strong.Magnetic (info info_le info_mono)
open Chain.Scale.Report.Gain.Joining
open Network
open SiteData (shadow)
open scoped Classical

variable {μ : FieldLaw 2} {U S T : Set Volume.Space} {X Y H Z W : Field 2 → ℝ}
    {x : Point 2} {L : ℝ} {ι : Type}
local notation "μ₀" => μ.toMeasure

def Situated (μ : FieldLaw 2) (U : Set Volume.Space) (X : Field 2 → ℝ) : Prop :=
  Capped μ.toMeasure X ∧ Measurable[info (Volume.center ⁻¹' U)] X

theorem Situated.mono (h : Situated μ U X) (hu : U ⊆ T) : Situated μ T X :=
  ⟨h.1,h.2.mono (info_mono (Set.preimage_mono hu)) le_rfl⟩

theorem Situated.mul (h : Situated μ U X) (g : Situated μ S Y) :
    Situated μ (U ∪ S) (X*Y) :=
  ⟨h.1.mul g.1,(h.mono Set.subset_union_left).2.mul (g.mono Set.subset_union_right).2⟩

theorem Situated.absolute (h : Situated μ U X) :
    GuardTest μ U (fun ω => |X ω|) := by
  obtain ⟨⟨hm,C,hC⟩,hu⟩ := h
  refine ⟨⟨hm.abs,C,by simpa only [abs_abs] using hC⟩,.of_forall fun _ => abs_nonneg _,?_⟩
  let _ : MeasurableSpace (Field 2) := info (Volume.center ⁻¹' U)
  exact hu.abs

structure Screened (μ : FieldLaw 2) (U : Set Volume.Space) (X Y : Field 2 → ℝ) : Prop where
  inside : Situated μ U X
  output : Situated μ U Y
  test : ∀ {S : Set Volume.Space} {H : Field 2 → ℝ}, Disjoint U S → Situated μ S H →
    (∫ ω, Y ω * H ω ∂μ.toMeasure) = ∫ ω, X ω * H ω ∂μ.toMeasure

theorem Situated.screened (h : Situated μ U X) : Screened μ U X X :=
  ⟨h,h,fun _ _ => rfl⟩

theorem Screened.mono (h : Screened μ U X Y) (hu : U ⊆ T) : Screened μ T X Y :=
  ⟨h.inside.mono hu,h.output.mono hu,fun hd => h.test (hd.mono_left hu)⟩

theorem Screened.mul (h : Screened μ U X Y) (g : Screened μ S Z W) (hd : Disjoint U S) :
    Screened μ (U ∪ S) (X*Z) (Y*W) := by
  refine ⟨h.inside.mul g.inside,h.output.mul g.output,?_⟩
  intro T H ht hu
  have h₁ := h.test (Set.disjoint_union_right.mpr
    ⟨hd,ht.mono_left Set.subset_union_left⟩) (g.output.mul hu)
  have h₂ := g.test (Set.disjoint_union_right.mpr
    ⟨hd.symm,ht.mono_left Set.subset_union_right⟩) (h.inside.mul hu)
  simp only [Pi.mul_apply] at h₁ h₂ ⊢
  simp only [mul_assoc,h₁]
  exact (integral_congr_ae (.of_forall fun _ => mul_left_comm ..)).trans
    (h₂.trans (integral_congr_ae (.of_forall fun _ => mul_left_comm ..)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
