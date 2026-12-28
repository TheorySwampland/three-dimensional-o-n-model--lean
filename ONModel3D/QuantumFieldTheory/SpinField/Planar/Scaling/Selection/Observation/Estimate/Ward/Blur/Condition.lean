module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Blur.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Shift

/-! # Signed terms and the common shell for the averaged velocity -/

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

open Discrete.Cover (partition Template interval)
open Equator.Peak.Wall (terminal)

def Circuits (ν : Law) (a : Spacing) (U : Raw) (p : RealTest) (i : Separate.Test)
    (s : Spacing) (q : ℕ) (h : ℝ) (M r : ℕ) (E : ℝ) : Prop :=
  ∃ (D : Finset Site) (l : ℕ) (B : ℝ) (hU : Construction.Mesh.Local ν U l B),
    Supported D (samples ν a i.f) ∧
    Supported D (samples ν a (fun _ : Fin 2 => Tail.truncate s p)) ∧
    ∀ P ∈ probes ν a D p i s q h M r, |Probe.evaluate hU P| ≤ 2 * a.val * E

def Shell (ν : Law) (a : Spacing) (U : Raw) (p : RealTest) (i : Separate.Test)
    (hn : 0 < i.n) (s : Spacing) (q : ℕ) (h : ℝ) (k m M r : ℕ) (t₀ t κ L C E : ℝ) : Prop :=
  ∀ hM : 0 < M, ∃ (b : Template) (u : Fin i.n → Fin 2) (v : Fin 2 → Fin 2),
    Discrete.Common.Control (partition a m M b)
      (wordWindow a m M hM hn h r) ν U i.l (points ν a i)
      (Singular.word ν i.n a u) t₀ t κ interval L C E ∧
    Discrete.Common.Control (partition a m M b)
      (pairWindow a m M hM h r) ν U (fun _ => 0)
      (nodes ν a s p q) (Singular.pair ν k a v) t₀ t κ interval L C E

def CircuitBound (ν : Law) (U : ℝ → Raw) (p : RealTest) (i : Separate.Test)
    (h ξ σ : ℝ) : Prop :=
  ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ᶠ t in atTop,
    Circuits ν (spacing t) (U t) p i (scale ξ σ t) (width ξ σ t) h
      (horizon (spacing t) (error ξ t ^ σ)) (width ξ (3*σ) t) (C * error ξ t ^ γ)

def ShellBound (ν : Law) (U : ℝ → Raw) (p : RealTest) (i : Separate.Test)
    (hn : 0 < i.n) (h t₀ η ξ σ : ℝ) : Prop :=
  ∃ (k : ℕ) (κ L C γ : ℝ), η < κ ∧ 0 ≤ C ∧ 0 < γ ∧ ∀ᶠ t in atTop,
    Shell ν (spacing t) (U t) p i hn (scale ξ σ t) (width ξ σ t) h k
      (width ξ (2*σ) t) (horizon (spacing t) (error ξ t ^ σ)) (width ξ (3*σ) t)
      t₀ t κ L C (error ξ t ^ γ)

def ModulusBound (ν : Law) (p : RealTest) (i : Separate.Test) (h ξ σ : ℝ) : Prop :=
  ∃ K J : ℝ, 0 ≤ K ∧ ∀ᶠ t in atTop, ∀ D : Finset Site,
    Supported D (samples ν (spacing t) i.f) →
    Supported D (samples ν (spacing t) (fun _ : Fin 2 => Tail.truncate (scale ξ σ t) p)) →
    ∀ P ∈ probes ν (spacing t) D p i (scale ξ σ t) (width ξ σ t) h
      (horizon (spacing t) (error ξ t ^ σ)) (width ξ (3*σ) t), ∀ j,
      Probe.modulus ν P (axisStep j) ≤ K * error ξ t ^ (-J) * terminal t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Blur
end
