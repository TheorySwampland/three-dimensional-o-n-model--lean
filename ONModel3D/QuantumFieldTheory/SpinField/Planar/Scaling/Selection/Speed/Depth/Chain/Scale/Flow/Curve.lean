module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Flow.Entrance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Bit.Curve

/-! Every positive-depth entry of the physical curve is given
by a single marked entrance. Its derivative has one signed row
at the terminal level and no derivatives of the spin measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Flow

open Critical Filter MeasureTheory Reference
open Recovery.Layer.Band (Tree)
open Recovery.Layer.Band.Tree (child)
open Recovery.Letter
open Gain.Private (differential differential_deriv)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
variable {A : Type} [Fintype A] {m N : ℕ}
open Meet.Restart Recovery.Letter.Restart

def wordDerivative (ν : ProbabilityMeasure Ω) (S : LatticeFamily) (p : RealTest) (d : Spacing)
    (ψ : RealTest) (b : Law A) (e : Tag.Gain) (freq : ℝ)
    (K : Site → Word (A × Tag.Bits) m → Law (A × Tag.Bits))
    (n : ℕ) (x : ℝ) (v : Word (A × Tag.Bits) N) :=
  let P := entrance ν S p d ψ b e freq x
  let V := rate ν S p d ψ b e freq x
  ∫ σ, slope ((Tree.push K)^[n] (P σ)) (drive K (P σ) (V σ) n) v ∂ν.toMeasure

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily}
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {q r k : ℕ} {J : Type} [Fintype J]
    (hS : IsRawField S) (p : RealTest) (d : Spacing) (ψ : RealTest)
    (f : Piece.Row q r → RealTest) (R : Tag.Vector (Piece.Row q r) → Law A)
    (hR : ∀ a, Continuous fun y => (R y).mass a)
    (e : Tag.Gain) (freq : ℝ) (g : J → RealTest) (m : ℕ) (z t : ℝ)

include hS

theorem curve_integral (hk : 0 < k) (x : ℝ) (v : Word (A × Tag.Bits) N) :
    let K := Tagged.Omit.channel ψ f R e freq g m z t
    let U := Meet.Restart.Vector.reader (Tag.tests ψ f) (Tag.channel e R freq)
      (Tag.channel_continuous e R freq hR)
    let T := Mask.update ψ f R e freq g m z t
    let s := x - Real.log (width m) * k
    let P := entrance ν S p d ψ (R 0) e freq s
    entries (Seed.curve ν S p d U K k x) (box N) v =
      ∫ σ, word ((Tree.push T)^[k] (P σ)) v ∂ν.toMeasure := by
  intro K U T s P
  let B : Tag.Vector Empty → Law A := fun _ => R 0
  let F := Tag.tests ψ (fun _ : Empty => ψ)
  let G := Tag.channel e B freq
  have hG := Tag.channel_continuous e B freq (fun a =>
    show Continuous (fun _ : Tag.Vector Empty => (R 0).mass a) from continuous_const)
  let E := Meet.Restart.Vector.reader F G hG
  let μ := (law ν S (probeUnit ν S p) (Speed.spacing s)).map (fun ω => d.val • ω)
  have he (M : ℕ) (w : Word (A × Tag.Bits) M) :
      entries (E.sensor.draw μ) (box M) w = ∫ σ, word (P σ) w ∂ν.toMeasure :=
    Seed.entries_weight G (box M) w hS p d F hG s
  have hK : Meet.Mixing.Interior K := Tagged.Omit.interior
  have ht := integral_entries hK (P := P) (entrance_continuous hS s) he k v
  have hr : Meet.Terminal.rule hK = T := Tagged.Omit.rule
  rw [hr] at ht
  have hy : Seed.curve ν S p d U K k x = Seed.curve ν S p d E K k x :=
    curve_constant_eq p d ψ f R hR e freq g m z t hk x
  rw [hy]
  exact ht

theorem curve_deriv (hk : 0 < k) {x : ℝ}
    (hx : 0 < probeNorm ν S p (Speed.spacing (x - Real.log (width m) * k)))
    (v : Word (A × Tag.Bits) N) :
    let K := Tagged.Omit.channel ψ f R e freq g m z t
    let U := Meet.Restart.Vector.reader (Tag.tests ψ f) (Tag.channel e R freq)
      (Tag.channel_continuous e R freq hR)
    let T := Mask.update ψ f R e freq g m z t
    let s := x - Real.log (width m) * k
    HasDerivAt (fun y => entries (Seed.curve ν S p d U K k y) (box N) v)
      (wordDerivative ν S p d ψ (R 0) e freq T k s v) x := by
  intro K U T s
  let P := entrance ν S p d ψ (R 0) e freq
  let V := rate ν S p d ψ (R 0) e freq
  let F := fun y => ∫ σ, word ((Tree.push T)^[k] (P y σ)) v ∂ν.toMeasure
  have hs : HasDerivAt F (wordDerivative ν S p d ψ (R 0) e freq T k s v) s := by
    refine integral_deriv T (P := P) (V := V) ?_ k v
    filter_upwards [(Observation.hasDerivAt_norm hS hx).continuousAt.tendsto.eventually_const_lt hx]
      with y hy
    exact regular hS hy
  have hu : HasDerivAt (fun y : ℝ => y - Real.log (width m) * k) 1 x :=
    (hasDerivAt_id' x).sub_const _
  have he : (fun y => entries (Seed.curve ν S p d U K k y) (box N) v) =
      F ∘ (fun y => y - Real.log (width m) * k) :=
    funext fun y => curve_integral hS p d ψ f R hR e freq g m z t hk y v
  rw [he]
  simpa only [one_smul] using hs.scomp x hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Flow
end
