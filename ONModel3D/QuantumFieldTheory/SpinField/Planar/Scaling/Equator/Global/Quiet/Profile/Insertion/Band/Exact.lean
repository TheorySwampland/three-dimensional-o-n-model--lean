module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Band.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Mean

/-! The two contact corrections differ only by their magnetic count.
The local length cancels exactly. Under a common punctured source
the same subtraction appears in the shifted magnetic band. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open Real MeasureTheory Stress.Fixed
open Set (Icc)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Rigid.Special.Source.Insertion (point_bounded bulk insert_eq mean_sub mean_smul)

variable {F : Frame} {u v w B : ℝ} {f g : Point 2 → ℝ} {H : Observable}

theorem read_smul (F : Frame) (f g : Point 2 → ℝ) (a : ℝ) (X : Observable) :
    F.read f g (a • X) = a * F.read f g X := by
  simp only [read,Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul,mul_div_assoc]

theorem bulk_weight (F : Frame) (u : ℝ) (z : Site) (f : Point 2 → ℝ) :
    bulk F u z f = shift z F.A * F.weight (-F.removed u z f) := by
  funext σ
  simp only [bulk,Pi.mul_apply,weight,field,Pi.neg_apply,neg_mul,integral_neg]

theorem bulk_bounded (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A) (hf : CompactSource f)
    (u : ℝ) (z : Site) : IsBoundedObservable (bulk F u z f) := by
  have hg := hf.removed F u z
  rw [bulk_weight]
  exact (hA.translate z).mul (covered_weight hρ (f := -F.removed u z f)
    ⟨hg.integrable.neg,hg.compact.neg⟩)

theorem insert_bounded (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A) (hf : CompactSource f)
    (u : ℝ) (z : Site) (ω : Point 2 → ℝ) : IsBoundedObservable (F.insert u z f ω) :=
  (bulk_bounded hρ hA hf u z).sub ((point_bounded hρ _).smul _)

theorem insert_read (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A)
    (hf : PositiveSource f B) (hh : IsBoundedObservable H)
    (u : ℝ) (z : Site) (ω : Point 2 → ℝ) :
    F.mean f (F.insert u z f ω * H) = F.through z f F.A H u -
      F.correction u z ω * f (F.position z) * F.mean f (F.point (F.position z) * H) := by
  let b := F.correction u z ω * f (F.position z)
  have h₁ : IsBoundedObservable (bulk F u z f * H) :=
    (bulk_bounded hρ hA hf.toCompactSource u z).mul hh
  have h₂ : IsBoundedObservable (b • (F.point (F.position z) * H)) :=
    ((point_bounded hρ _).mul hh).smul _
  rw [Rigid.Special.Source.Insertion.insert_eq,sub_mul,smul_mul_assoc,mean_sub (covered_weight hρ hf.toCompactSource) h₁ h₂,
    mean_smul,through,read_replace hρ (hf.blank F u z).integrable hf.integrable]
  rw [blank,sub_right_comm f (F.removed u z f) f,sub_self,zero_sub,bulk_weight,
    mul_right_comm (shift z F.A) (F.weight _) H]
  rfl

theorem packet_read (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A)
    (hu : 0 < u) (hv : v ∈ Icc u (2*u)) (ht : 128 ≤ u*exp F.t)
    (hm : F.ρ + exp (-F.t) ≤ u/2) (hf : PositiveSource f B)
    (hh : IsBoundedObservable H) (z : Site) (w : ℝ) :
    F.through z f (F.packet u v z f) H w =
      F.read f (F.blank w z f) (shift z F.A * H * F.field (F.band u v z f)) -
        (f (F.position z) * (F.count u - F.count v)) * F.through z f F.bare H w := by
  let b := f (F.position z) * (F.count u - F.count v)
  have h₁ : IsBoundedObservable (shift z F.A * H * F.field (F.band u v z f)) :=
    ((hA.translate z).mul hh).mul (covered_field hρ (hf.band F z hu hv.1).toCompactSource)
  have h₂ : IsBoundedObservable (b • (shift z F.bare * H)) :=
    ((F.bare_bounded.translate z).mul hh).smul _
  rw [through,packet_shift hρ hu hv ht hm hf,sub_mul,smul_mul_assoc,
    mul_right_comm (shift z F.A) _ H,read_sub hρ (hf.blank F w z).toCompactSource h₁ h₂,read_smul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
