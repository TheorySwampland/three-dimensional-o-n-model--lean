module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Endpoint

/-! Exterior estimates with different distances of the two marks to the
source center. The price exponents are fixed before choosing the rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric

open Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Lattice (Window)
open Source.Cloud (leg)
open Source.Insertion (cov)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {G : Primitive.Control}
    {A B M a q p D l m e K C δ R u v σ d H : ℝ} {w : Window} {c : Point 2}
    {z : Site} {f g ω : Point 2 → ℝ}

structure Decay (σ A : ℝ) (c : Point 2) (f : Point 2 → ℝ) : Prop where
  size : ∀ y, f y ≤ A*(depth (y-c))^(-(17/4:ℝ))
  smooth : ∀ y x, dist y x ≤ 1 →
    |f y-f x| ≤ A*(depth (x-c))^(-(17/4:ℝ))*dist y x^σ

def vacuum (F : Frame) (z : Site) :=
  ∫ η, (F.A * shift z F.A) η ∂F.ν.toMeasure

def Reading (F : Frame) (z : Site) (a u v : ℝ) (f ω : Point 2 → ℝ)
    (K A C H d R δ : ℝ) :=
  |F.pair u v z f ω - vacuum F z| ≤ K*A^C*a^2*H^2*d^(-3+δ)*R^(-4-8*δ) ∧
  |cov F f (F.point 0) (leg F a v z f ω)| ≤ K*A^C*H*d^(1+10*δ)*R^(-4-8*δ) ∧
  |F.one v z f ω| ≤ K*A^C*a*H*d^(1+10*δ)*R^(-4-8*δ)

def Target (S : Shell ν B G) (δ : ℝ) :=
  ∃ C ≥ (1:ℝ), ∃ e₀ > (0:ℝ), ∀ e ∈ Ioc (0:ℝ) e₀, ∀ p ∈ Ioc (0:ℝ) e₀,
    ∀ D ≥ (1:ℝ), ∃ K ≥ (1:ℝ), ∃ N : ℝ,
      ∀ (F : Frame) (h : ν = F.ν) (w : Window) (M a q l m : ℝ), N ≤ M →
        Packet F (h ▸ S) w M a q p D l → m ∈ Icc 0 (e*M) → exp (50*m) ≤ w.f →
        w.L ≤ exp (e*M) → w.u ≤ e → w.u ≤ e*w.a →
        ∀ A ≥ (1:ℝ), ∀ c f ω, PositiveSource f B → Decay S.σ A c f →
        ∀ z, let R := ‖F.position z‖
             R ∈ Icc (K*A^C*depth c) (4*w.L) →
             ∀ H ≥ (1:ℝ), |F.correction 1 0 ω| ≤ H*a → |F.correction 1 z ω| ≤ H*a →
             ∀ u ∈ Icc l w.u, ∀ v ∈ Icc l w.u,
               Reading F z a u v f ω K A C H (depth c) R δ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric
end
