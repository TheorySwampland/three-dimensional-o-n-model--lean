module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Density
import Mathlib.Tactic.Ring

/-! The mean and the covariance with a fixed bounded reading
both see the same two terms from a differentiated insertion. One
term has an ordinary density, the other lies at the insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Insertion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame)
open scoped Topology

open Stress.Fixed
open Equator.Quiet.Profile.Insertion (cut)

structure Test (F : Frame) (L : Observable → ℝ) : Prop where
  sub : ∀ X Y, IsBoundedObservable X → IsBoundedObservable Y → L (X - Y) = L X - L Y
  scale : ∀ r : ℝ, ∀ X, L (r • X) = r * L X
  volume : ∀ g, Integrable g → ∀ X, IsBoundedObservable X → Density F g (fun Z => L (Z * X))

def endpoint (F : Frame) (u : ℝ) (z : Site) (f ω : Point 2 → ℝ)
    (L : Observable → ℝ) := charge F u z f ω * L (F.point (F.position z))

def innerDensity (F : Frame) (u : ℝ) (z : Site) (f ω : Point 2 → ℝ)
    (L : Observable → ℝ) (x : Point 2) :=
  drive F f ω x * cut u (x - F.position z) * L (F.point x * bulk F u z f)

namespace Test

variable {F : Frame} {f ω b : Point 2 → ℝ} {Y : Observable}

theorem average (hρ : 0 < F.ρ) (hw : IsBoundedObservable (F.weight f)) :
    Test F (F.mean f) :=
  ⟨fun _ _ => mean_sub hw, mean_smul _ _, fun _ hg _ hx => Density.average hρ hg hw hx⟩

theorem covariance (hρ : 0 < F.ρ) (hw : IsBoundedObservable (F.weight f))
    (hy : IsBoundedObservable Y) : Test F (fun X => cov F f X Y) := by
  refine ⟨?_, ?_, fun _ hg _ hx => Density.product_cov hρ hg hw hx hy⟩
  · intro X Z hx hz
    have h₁ : IsBoundedObservable (X * Y) := hx.mul hy
    have h₂ : IsBoundedObservable (Z * Y) := hz.mul hy
    simp only [cov, sub_mul X Z, mean_sub hw h₁ h₂, mean_sub hw hx hz]
    ring
  · intro r X
    have he : r • X * Y = r • (X * Y) := by
      funext σ
      simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [cov, cov, he, mean_smul, mean_smul]
    ring

theorem leg_density {L : Observable → ℝ} (h : Test F L) (hρ : 0 < F.ρ)
    {u : ℝ} {z : Site} (hx : IsBoundedObservable (bulk F u z f))
    (hm : Measurable (F.removed u z (driveTest F f ω b)))
    (hi : Integrable (F.removed u z (driveTest F f ω b))) :
    Integrable (fun x => b x * innerDensity F u z f ω L x) ∧
    L (leg F u z f ω b) =
      -(∫ x, b x * innerDensity F u z f ω L x) - b (F.position z) * endpoint F u z f ω L := by
  let G := F.removed u z (driveTest F f ω b)
  have hf : IsBoundedObservable (F.field G) := field_bounded hρ hm hi
  have hb : IsBoundedObservable (F.field G * bulk F u z f) := hf.mul hx
  have hd := h.volume G hi _ hx
  have he : (fun x => G x * L (F.point x * bulk F u z f)) =
      fun x => b x * innerDensity F u z f ω L x := by
    funext x
    simp only [G, Frame.removed, driveTest, Pi.mul_apply, innerDensity]
    ring
  refine ⟨he ▸ hd.integrable, ?_⟩
  rw [leg, mul_comm (bulk F u z f), ← neg_one_smul ℝ (F.field G * bulk F u z f),
    h.sub _ _ (hb.smul (-1)) ((point_bounded hρ _).smul _), h.scale, h.scale,
    hd.value, he, endpoint]
  ring

end Test

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Insertion
end
