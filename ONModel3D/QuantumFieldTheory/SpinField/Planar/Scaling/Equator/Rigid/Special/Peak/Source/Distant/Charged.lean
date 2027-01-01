module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Long
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Endpoint.Definition

/-! Retain the decay estimate after replacing either insertion
by its local magnetic term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical Real Set Stress.Fixed
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame cut)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)

def ChargedTail {ν : Construction.Mesh.Grid.Law} {A : ℝ} {g : Primitive.Control} (S : Shell ν A g) :=
  ∃ α > (0:ℝ), ∃ C ≥ (1:ℝ), ∃ e₀ > (0:ℝ), ∀ e ∈ Ioc (0:ℝ) e₀, ∀ p ∈ Ioc (0:ℝ) e₀,
    ∀ D ≥ (1:ℝ), ∃ K ≥ (1:ℝ), ∃ N : ℝ,
      ∀ (F : Frame) (h : ν = F.ν) (w : Window) (M a q l d : ℝ), N ≤ M →
        Packet F (h ▸ S) w M a q p D l → d ∈ Icc 0 (e*M) → exp (50*d) ≤ w.f →
        w.L ≤ exp (e*M) → w.u ≤ e → w.u ≤ e*w.a →
        ∀ ρ L c x, Range 1 ρ L c x d → ∀ ω f, Shape 1 ρ L c ω → Wide L c x f →
          0 ≤ f → ∀ η ∈ Icc (0:ℝ) 1, ∀ ω' : Point 2 → ℝ, (∀ y, |ω' y - ω y| ≤ 1) →
            ∀ R ≥ K*(ρ⁻¹*depth x*L*depth c)^C, ∀ m : Endpoint.Mode,
            ∀ J : Site → ℝ, Endpoint.Bound F m J →
            (∀ z, J z ≠ 0 → R ≤ ‖F.position z‖) →
            ∀ i,
              |Endpoint.read F w a (F.source (cut w.f) ω + η • f) ω' J i m| ≤
                  K * R^(-α)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
