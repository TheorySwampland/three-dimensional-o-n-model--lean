module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Target

/-! Estimate the uncentered two-hole moment in the sector in which the source and both marked sites are far apart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Separated

open Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Lattice (Window)
open Asymmetric (Decay vacuum)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {G : Primitive.Control}
    {A B M a q p D l m e K C δ R u v σ d H : ℝ} {w : Window} {c : Point 2}
    {z : Site} {f g ω : Point 2 → ℝ}

def Target (S : Shell ν B G) (δ : ℝ) :=
  ∀ C' ≥ (1:ℝ), ∃ C ≥ (1:ℝ), ∃ e₀ > (0:ℝ), ∀ e ∈ Ioc (0:ℝ) e₀,
    ∀ p ∈ Ioc (0:ℝ) e₀, ∀ D ≥ (1:ℝ), ∀ K' ≥ (1:ℝ), ∃ K ≥ (1:ℝ), ∃ N : ℝ,
      ∀ (F : Frame) (h : ν = F.ν) (w : Window) (M a q l m : ℝ), N ≤ M →
        Packet F (h ▸ S) w M a q p D l → m ∈ Icc 0 (e*M) → exp (50*m) ≤ w.f →
        w.L ≤ exp (e*M) → w.u ≤ e → w.u ≤ e*w.a →
        ∀ A ≥ (1:ℝ), ∀ c f ω, PositiveSource f B → Decay S.σ A c f →
        ∀ z, let R := ‖F.position z‖
             K*A^C ≤ depth c → depth c/(K'*A^C') ≤ depth (F.position z-c) →
             depth c/(K'*A^C') ≤ R → R ≤ depth c*K'*A^C' → R ∈ Icc 1 (4*w.L) →
             ∀ H ≥ (1:ℝ), |F.correction 1 0 ω| ≤ H*a → |F.correction 1 z ω| ≤ H*a →
             ∀ u ∈ Icc l w.u, ∀ v ∈ Icc l w.u,
               |F.mean f (F.insert u 0 f ω * F.insert v z f ω) - vacuum F z| ≤
                  K*A^C*a^2*H^2*(depth c)^(-7-δ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Separated
end
