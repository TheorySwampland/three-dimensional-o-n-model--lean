module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trim.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Line

/-! A coefficient estimate at the actual holes and at every enlarged hole, relative to the unperturbed mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame CompactSource)
open Source.Expansion (affine vary)
open Source.Lattice (Window)
open Source.Insertion (cov drift driveTest coefficient)

variable {F : Frame} {w : Window} {f g k ω b W : Point 2 → ℝ} {x : Point 2}
    {J : Site → ℝ} {i : Fin 3} {a t u v : ℝ}

open Source.Expansion (Series)
open Interpolate (Controlled Increment)
variable {C D p K L ε : ℝ}

open Equator.Quiet.Profile.Insertion (PositiveSource)
open Source.Expansion (Schedule Line)

namespace Trial

variable {B H M b l q r X p' : ℝ} {S : Schedule F.ν B} {z : Site}

def price {ν : Construction.Mesh.Grid.Law} {B : ℝ} (S : Schedule ν B) (K r V : ℝ) :=
  (8*S.high^2*r^(-(14:ℝ))+4*|V|)*K

structure Envelope (F : Frame) {B : ℝ} (S : Schedule F.ν B) (f g : Point 2 → ℝ)
    (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  mass : Series (4*K) (partition F f g)
  true_series : ∀ {a l q X b u v z ω}, Line F S a l q X b u v z f 0 ω → ∀ V,
    Series (price S K l V)
      (fun t => Source.Expansion.weighted F a u v z f g ω V t / (F.mass f)^2)
  adjusted : ∀ {a l q X b u v z ω}, Line F S a l q X b u v z f 0 ω →
    ∀ {r}, r ∈ Icc l b → ∀ V,
      Series (price S K r V)
        (fun t => Source.Expansion.adjusted F a u v z f g ω V r t / (F.mass f)^2)

structure SourceData (f g : Point 2 → ℝ) (B H : ℝ) : Prop where
  uniform : ∀ t ∈ Icc (0:ℝ) 1, PositiveSource (affine f g t) B
  holder : ∀ t ∈ Icc (0:ℝ) 1, ∀ y z : Point 2, dist y z ≤ 1 →
    |affine f g t y - affine f g t z| ≤ H * dist y z^(1/8:ℝ)

end Trial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
