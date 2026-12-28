module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Blur

/-! # The shell velocities and tensor probes after three lattice averages -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Blur

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Equator.Trace.Difference (delta spike pair thicken loop frame)
open Stress.Fixed.Construction.Displacement renaming step → axisStep

open Equator.Trace
open Equator.Trace.Source.Local (Supported samples Probe blur blur_delta blur_sub blur_sum blur_eq)
open Discrete.Cover (Law Layout Plateau box_le horizon wordRadius pairRadius Sizes FixedRadius)
open Speed (spacing error)
open Discrete (Raw)
open Tail (points nodes pairWeight scale)
open Contact (width width_bounds)

variable {ν : Law} {D : Finset Site} {p : RealTest} {i : Separate.Test}
    {n q m M r H : ℕ} {x : Fin n → Site} {a s : Spacing} {h ξ σ t : ℝ}

def triple (r : ℕ) (f : Site → ℝ) : Site → ℝ := blur r (blur r (blur r f))

def wordField (a : Spacing) (h : ℝ) (r : ℕ) : Discrete.Cover.Flow n :=
  fun x j => triple r (flow a (wordRadius a h) x j)

def pairField (a : Spacing) (h : ℝ) (r : ℕ) : Discrete.Cover.Flow 2 :=
  fun x j => triple r (Ward.pairField a h x j)

def wordWindow (a : Spacing) (m M : ℕ) (hM : 0 < M) (hn : 0 < n) (h : ℝ) (r : ℕ) :=
  Discrete.Cover.window a m M hM hn (wordField a h r)

def pairWindow (a : Spacing) (m M : ℕ) (hM : 0 < M) (h : ℝ) (r : ℕ) :=
  Discrete.Cover.window a m M hM (by decide : 0 < 2) (pairField a h r)

def mainProbe (ν : Law) (a : Spacing) (D : Finset Site)
    (i : Separate.Test) (h : ℝ) (M r : ℕ) : Probe :=
  ∑ k : Fin i.n, ∑ l, ∑ j, ∑ y ∈ box M, Source.Local.signed D
    (Source.Local.mask (samples ν a i.f) k
      (fun z => triple r (potential a (wordRadius a h) z l j) y)) i.l ν l j y

def referenceProbe (ν : Law) (a : Spacing) (D : Finset Site)
    (s : Spacing) (p : RealTest) (q : ℕ) (h : ℝ) (M r : ℕ) : Probe :=
  pairProbe ν a D (fun _ => 0) s p q
    (fun x i j => triple r (jointPotential a h x i j)) M

def probes (ν : Law) (a : Spacing) (D : Finset Site) (p : RealTest)
    (i : Separate.Test) (s : Spacing) (q : ℕ) (h : ℝ) (M r : ℕ) : Set Probe :=
  {mainProbe ν a D i h M r,referenceProbe ν a D s p q h M r}

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Blur
end
