module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Weight

/-! Price for replacing either small insertion by a distant mask
inside a region of small source amplitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical Real Set Stress.Fixed
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)

def Restore {ν : Construction.Mesh.Grid.Law} {A : ℝ} {g : Primitive.Control} (S : Shell ν A g) (δ : ℝ) :=
  ∃ e₀ > (0:ℝ), ∀ e ∈ Ioc (0:ℝ) e₀, ∀ p ∈ Ioc (0:ℝ) e₀,
    ∀ D ≥ (1:ℝ), ∃ K ≥ (10^10:ℝ), ∃ N : ℝ,
      ∀ (F : Frame) (h : ν = F.ν) (w : Window) (M a q l d : ℝ), N ≤ M →
        Packet F (h ▸ S) w M a q p D l → d ∈ Icc 0 (e*M) → exp (50*d) ≤ w.f →
        w.L ≤ exp (e*M) → w.u ≤ e → w.u ≤ e*w.a →
        ∀ r ∈ Icc K (8*w.L), ∀ b ∈ Ioc (0:ℝ) 1, b*r^3 ≤ 1 →
          ∀ z f ω, PositiveSource f A →
            (∀ y, dist y (F.position z) ≤ r/10^5 → f y ≤ b) →
            (∀ y, dist y (F.position z) ≤ 1 →
              |f y-f (F.position z)| ≤ b*dist y (F.position z)^S.σ) →
            ∀ H ≥ (1:ℝ), |F.correction 1 z ω| ≤ H*a → ∀ u ∈ Icc l w.u,
              Paid (F.region z (r/10^7)) (F.site f)
                (F.insert u z f ω - F.mask (r/10^8) z f (shift z F.A)) (K*H*a*b*r^δ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
