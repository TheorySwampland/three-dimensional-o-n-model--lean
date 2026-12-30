module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Blank
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Field

/-! A common denominator gives an exact identity for changing
the source in a signed reading. The first variation is separated
before the nonlinear remainder is estimated. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open MeasureTheory Real Stress.Fixed
open QFTInfra.Foundation (Point)
open Rigid.Special.Source.Insertion (point_integrable)

variable {F : Frame} {f g k : Point 2 → ℝ} {X Y : Observable}

theorem covered_field (hρ : 0 < F.ρ) (hf : CompactSource f) :
    IsBoundedObservable (F.field f) := by
  obtain ⟨D,hd⟩ := F.covers_compact hf.compact
  rw [hd.probe hρ hf.integrable]
  exact Price.probe_bounded ..

theorem field_sub (hρ : 0 < F.ρ) (hg : Integrable g) (hk : Integrable k) :
    F.field (g-k) = F.field g - F.field k := by
  funext σ
  simp only [field,Pi.sub_apply,sub_mul,integral_sub
    (point_integrable hρ hg σ) (point_integrable hρ hk σ)]

theorem read_sub (hρ : 0 < F.ρ) (hf : CompactSource g) (hx : IsBoundedObservable X)
    (hy : IsBoundedObservable Y) :
    F.read f g (X-Y) = F.read f g X - F.read f g Y := by
  have hw := covered_weight hρ hf
  simp only [read,Pi.sub_apply,sub_mul,integral_sub
    ((hx.mul hw).integrable _) ((hy.mul hw).integrable _),sub_div]

theorem read_replace (hρ : 0 < F.ρ) (hg : Integrable g) (hk : Integrable k) :
    F.read f g X = F.read f k (X * F.weight (g-k)) := by
  have he (σ) : F.weight (g-k) σ * F.weight k σ = F.weight g σ := by
    rw [weight,weight,weight,field_sub hρ hg hk,Pi.sub_apply,← exp_add,sub_add_cancel]
  simp only [read,Pi.mul_apply,mul_assoc,he]

theorem read_change (hρ : 0 < F.ρ) (hg : CompactSource g) (hk : CompactSource k)
    (hx : IsBoundedObservable X) :
    F.read f g X - F.read f k X = F.read f k (X * (F.weight (g-k)-1)) := by
  rw [read_replace hρ hg.integrable hk.integrable,mul_sub,mul_one,
    read_sub (X := X * F.weight (g-k)) hρ hk (hx.mul (covered_weight hρ (hg.sub hk))) hx]

theorem read_linear (hρ : 0 < F.ρ) (hg : CompactSource g) (hk : CompactSource k)
    (hx : IsBoundedObservable X) :
    F.read f g X - F.read f k X - F.read f k (X * F.field (g-k)) =
      F.read f k (X * (F.weight (g-k)-1-F.field (g-k))) := by
  have h₁ : IsBoundedObservable (F.weight (g-k)-1) :=
    (covered_weight hρ (hg.sub hk)).sub (.of_continuous continuous_const)
  rw [read_change hρ hg hk hx,← read_sub (X := X * (F.weight (g-k)-1))
    (Y := X * F.field (g-k)) hρ hk (hx.mul h₁)
    (hx.mul (covered_field hρ (hg.sub hk))),mul_sub X (F.weight (g-k)-1)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
