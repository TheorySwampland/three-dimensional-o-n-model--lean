module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Target

/-! Price each endpoint change on the long part of the first spatial moment. Depending on the position of the center, the summable distance can be measured from either endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Calibration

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
open Source.Cloud (leg)
open Source.Insertion (cov)
variable {r T U V X L : ℝ}

def price (D d k : ℝ) (δ : ℝ) := D^(-3-δ)*(d^(-3-δ)+k^(-3-δ))

def Target (S : Shell ν B G) (δ : ℝ) :=
  ∃ C ≥ (1:ℝ), ∃ e₀ > (0:ℝ), ∀ e ∈ Ioc (0:ℝ) e₀, ∀ p ∈ Ioc (0:ℝ) e₀,
    ∀ D ≥ (1:ℝ), ∃ K ≥ (1:ℝ), ∃ N : ℝ,
      ∀ (F : Frame) (h : ν = F.ν) (w : Window) (M a q l m : ℝ), N ≤ M →
        Packet F (h ▸ S) w M a q p D l → m ∈ Icc 0 (e*M) → exp (50*m) ≤ w.f →
        w.L ≤ exp (e*M) → w.u ≤ e → w.u ≤ e*w.a →
        ∀ A ≥ (1:ℝ), ∀ c f ω, PositiveSource f B → Decay S.σ A c f →
        ∀ z, let k := ‖F.position z‖
             let d := depth (F.position z-c)
             k ∈ Icc (10^10:ℝ) (4*w.L) →
             ∀ H ≥ (1:ℝ), |F.correction 1 0 ω| ≤ H*a → |F.correction 1 z ω| ≤ H*a →
             ∀ u ∈ Icc l w.u, ∀ v ∈ Icc l w.u,
               k*(depth c)^(-(17/4:ℝ))*|cov F f (F.point 0) (leg F a v z f ω)| ≤
                 K*A^C*H*price (depth c) d k δ ∧
               k*d^(-(17/4:ℝ))*|cov F f (leg F a u 0 f ω) (F.point (F.position z))| ≤
                 K*A^C*H*price (depth c) d k δ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Calibration
end
