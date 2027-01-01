module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Distance.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Stamped
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Separated.Target

/-! Uniform forms of the source bounds at a visited frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame PositiveSource dyadicCost)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Equator.Quiet.Profile (Primitive)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (coefficient)
open Asymmetric (Decay vacuum)

namespace Distance

variable {F : Frame} {g : Primitive.Control} {B d r u v w b M C a q l σ K H G x : ℝ}
    {z : Site} {f k ω : Point 2 → ℝ}
    {S : Shell F.ν B g} {W : Window} {c : Point 2}
    {A D R X L t p ε δ β : ℝ} {J : Site → ℝ} {i : Fin 3}


variable {ν : Construction.Mesh.Grid.Law} {e m ξ α U η T j K₀ C₀ C₁ K₁ : ℝ}
open Filter

def Stage (Y : Shell ν B g) (e p D N : ℝ)
    (f : (F : Frame) → ν = F.ν → Window → ℝ → ℝ → ℝ → ℝ → ℝ → Prop) :=
  ∀ (F : Frame) (h : ν = F.ν) (W : Window) (M a q l m : ℝ), N ≤ M → 5 ≤ m →
    Packet F (h ▸ Y) W M a q p D l → Widths W g Y.μ e m M → f F h W M a q l m

def Each (Y : Shell ν B g) (e p D : ℝ)
    (f : (F : Frame) → ν = F.ν → Window → ℝ → ℝ → ℝ → ℝ → ℝ → Prop) := ∃ N, Stage Y e p D N f

def One (F : Frame) (W : Window) (a B σ δ K C : ℝ) :=
  ∀ A ≥ (1:ℝ), ∀ c f ω, PositiveSource f B → Decay σ A c f →
    ∀ z, ‖F.position z‖ ≤ 4*W.L → depth c ≤ W.L →
      ∀ H ≥ (1:ℝ), |F.correction 1 z ω| ≤ H*a → ∀ v ∈ Icc W.v W.u,
        |F.one v z f ω| ≤ K*A^C*a*H*(depth (F.position z-c))^(-4-δ)

def Direct (F : Frame) (W : Window) (a B σ δ K C : ℝ) :=
  ∀ A ≥ (1:ℝ), ∀ c f ω, PositiveSource f B → Decay σ A c f →
    ∀ z, ‖F.position z‖ ∈ Icc (K*A^C*depth c) (4*W.L) →
      ∀ H ≥ (1:ℝ), |F.correction 1 0 ω| ≤ H*a → |F.correction 1 z ω| ≤ H*a →
      ∀ u ∈ Icc W.v W.u, ∀ v ∈ Icc W.v W.u,
        Asymmetric.Reading F z a u v f ω K A C H (depth c) ‖F.position z‖ δ

def Joined (F : Frame) (W : Window) (a B σ ε K C t x : ℝ) :=
  ∀ A ≥ (1:ℝ), ∀ c f ω, PositiveSource f B → Decay σ A c f →
    ∀ z, let R := ‖F.position z‖
         K*A^C ≤ depth c → depth c/(t*A^x) ≤ depth (F.position z-c) →
         depth c/(t*A^x) ≤ R → R ≤ depth c*t*A^x → R ∈ Icc 1 (4*W.L) →
         ∀ H ≥ (1:ℝ), |F.correction 1 0 ω| ≤ H*a → |F.correction 1 z ω| ≤ H*a →
          |Sparse.rawPair F W f ω z| ≤ K*A^C*a^2*H^2*(depth c)^(-7-ε)

def Complete (F : Frame) (W : Window) (a B σ β K C : ℝ) :=
  ∀ A ≥ (1:ℝ), ∀ c f ω, PositiveSource f B → Decay σ A c f → depth c ≤ W.L →
    ∀ H, Field F W ω c a H β → Bound F W f ω c a H (K*A^C) β

def Available (Y : Shell ν B g) (β : ℝ) :=
  ∃ C ≥ (1:ℝ), ∃ e₀ > (0:ℝ), ∀ e ∈ Ioc (0:ℝ) e₀, ∀ p ∈ Ioc (0:ℝ) e,
    ∀ D ≥ (1:ℝ), ∃ K ≥ (1:ℝ), Each Y e p D
      (fun F _ W _ a _ _ _ => Complete F W a B Y.σ β K C)

end Distance

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
