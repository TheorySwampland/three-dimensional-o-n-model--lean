module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Weight

/-! Exterior real moments used before differentiating the source
along a remote sensor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical Real Set Stress.Fixed
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame cut)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)

def Exterior {ν : Construction.Mesh.Grid.Law} {A : ℝ} {g : Primitive.Control} (S : Shell ν A g) :=
  ∃ C ≥ (1:ℝ), ∃ e₀ > (0:ℝ), ∀ e ∈ Ioc (0:ℝ) e₀, ∀ p ∈ Ioc (0:ℝ) e₀,
    ∀ D ≥ (1:ℝ), ∃ K ≥ (1:ℝ), ∃ N : ℝ,
      ∀ (F : Frame) (h : ν = F.ν) (w : Window) (M a q l d : ℝ), N ≤ M →
        Packet F (h ▸ S) w M a q p D l → d ∈ Icc 0 (e*M) → exp (50*d) ≤ w.f →
        w.L ≤ exp (e*M) → w.u ≤ e → w.u ≤ e*w.a →
        ∀ ρ L c x, Range 1 ρ L c x d → ∀ ω f, Shape 1 ρ L c ω → Test 1 x f →
          0 ≤ f → ∀ η ∈ Icc (0:ℝ) 1, ∀ J : Site → ℝ, (∀ z, |J z| ≤ 1) →
            (∀ z, J z ≠ 0 → K*(L*depth c)^C ≤ ‖F.position z‖) →
            ∀ i, K * (L*depth c)^C ≤ depth x →
              |∑ z ∈ box (F.extent w.L), J z * Source.Insertion.coefficient F w.a w.L i z *
                F.pair w.u w.v z (F.source (cut w.f) ω + η • f) ω| ≤
                  K * a^2 * (L*depth c)^C * depth x^(3/2:ℝ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
