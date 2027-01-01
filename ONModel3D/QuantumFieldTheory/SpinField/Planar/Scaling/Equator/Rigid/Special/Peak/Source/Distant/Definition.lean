module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Weight

/-! A remote sensor is required to preserve a power of the source
strength as well as summable angular decay. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical Real Set Stress.Fixed
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)

def Remote {ν : Construction.Mesh.Grid.Law} {A : ℝ} {g : Primitive.Control} (S : Shell ν A g) :=
  ∃ C ≥ (1:ℝ), ∃ e₀ > (0:ℝ), ∀ e ∈ Ioc (0:ℝ) e₀, ∀ p ∈ Ioc (0:ℝ) e₀,
    ∀ D ≥ (1:ℝ), ∃ K ≥ (1:ℝ), ∃ N : ℝ,
      ∀ (F : Frame) (h : ν = F.ν) (w : Window) (M a q l d : ℝ), N ≤ M →
        Packet F (h ▸ S) w M a q p D l → d ∈ Icc 0 (e*M) → exp (50*d) ≤ w.f →
        w.L ≤ exp (e*M) → w.u ≤ e → w.u ≤ e*w.a →
        ∀ ρ L c x, Range 1 ρ L c x d → ∀ ω f, Shape 1 ρ L c ω → Test 1 x f →
          ∀ J, Suitable F 1 c J → ∀ i, K * (L * depth c)^C ≤ depth x →
            |readWeighted F w ω f J i| ≤
              K * a^2 * ρ^(11/5:ℝ) * (L*depth c)^C * depth x^(-(5/2:ℝ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
