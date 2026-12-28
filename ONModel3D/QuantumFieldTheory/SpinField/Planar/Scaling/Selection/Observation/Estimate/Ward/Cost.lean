module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Close
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Aggregate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Singular.Allowance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Active

/-! # The two signed probes and their common shell table -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Equator.Trace.Difference (delta spike pair thicken loop frame)
open Stress.Fixed.Construction.Displacement renaming step → axisStep

open Equator.Trace.Source.Local (Supported samples Probe)
open Discrete.Cover (Law Layout Template partition levels interval horizon wordRadius
  pairRadius FixedRadius Sizes)
open Speed (spacing error)
open Discrete (Raw price signal changeError testError)
open Tail (points nodes pairWeight scale)
open Contact (width width_bounds)

variable {ν : Law} {p : RealTest} {i : Separate.Test} {hn : 0 < i.n}
    {a s : Spacing} {q m M k : ℕ} {h C E t₀ t κ L C' E' : ℝ}

def mainProbe (ν : Law) (a : Spacing) (D : Finset Site)
    (i : Separate.Test) (h : ℝ) (M : ℕ) : Probe :=
  Equator.Trace.Source.Local.word ν a D i.l i.f (wordRadius a h) M

def referenceProbe (ν : Law) (a : Spacing) (D : Finset Site)
    (s : Spacing) (p : RealTest) (q : ℕ) (h : ℝ) (M : ℕ) : Probe :=
  pairProbe ν a D (fun _ => 0) s p q (jointPotential a h) M

/-- Both finite sums are kept signed up to the last absolute value. -/
def Circuits (ν : Law) (a : Spacing) (U : Raw) (p : RealTest) (i : Separate.Test)
    (s : Spacing) (q : ℕ) (h : ℝ) (M : ℕ) (C E : ℝ) : Prop :=
  ∃ (D : Finset Site) (r : ℕ) (B : ℝ) (hU : Construction.Mesh.Local ν U r B),
    Supported D (samples ν a i.f) ∧
    Supported D (samples ν a (fun _ : Fin 2 => Tail.truncate s p)) ∧
    |Probe.evaluate hU (mainProbe ν a D i h M)| ≤ 2 * a.val * (C * E) ∧
    |Probe.evaluate hU (referenceProbe ν a D s p q h M)| ≤ 2 * a.val * (C * E)

/-- The tensor channel and the scalar subtraction table are shared
by all marked legs of both words. -/
def Shell (ν : Law) (a : Spacing) (U : Raw) (p : RealTest) (i : Separate.Test)
    (hn : 0 < i.n) (s : Spacing) (q : ℕ) (h : ℝ) (k m M : ℕ) (t₀ t κ L C E : ℝ) : Prop :=
  ∀ hM : 0 < M, ∃ (b : Template) (u : Fin i.n → Fin 2) (v : Fin 2 → Fin 2),
    Discrete.Common.Control (partition a m M b)
      (window a m M hM hn (fun _ => wordRadius a h)) ν U i.l (points ν a i)
      (Singular.word ν i.n a u) t₀ t κ interval L C E ∧
    Discrete.Common.Control (partition a m M b)
      (pairWindow a m M hM h) ν U (fun _ => 0)
      (nodes ν a s p q) (Singular.pair ν k a v) t₀ t κ interval L C E

variable {U : Raw}

theorem Circuits.mono (hw : Circuits ν a U p i s q h M C E)
    (hC : 0 ≤ C) (hE : 0 ≤ E) (hC' : C ≤ C') (hE' : E ≤ E') :
    Circuits ν a U p i s q h M C' E' := by
  have hu := mul_le_mul_of_nonneg_left (mul_le_mul hC' hE' hE (hC.trans hC'))
    (mul_nonneg zero_le_two a.property.le)
  obtain ⟨D,r,B,hU,hf,hg,h₁,h₂⟩ := hw
  exact ⟨D,r,B,hU,hf,hg,h₁.trans hu,h₂.trans hu⟩

theorem Shell.mono (hs : Shell ν a U p i hn s q h k m M t₀ t κ L C E)
    (hν : IsFreeBoundaryState betaChi ν) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hC' : C ≤ C') (hE' : E ≤ E') :
    Shell ν a U p i hn s q h k m M t₀ t κ L C' E' := by
  intro hM
  obtain ⟨b,u,v,hf,hg⟩ := hs hM
  refine ⟨b,u,v,hf.mono ?_ hC hE le_rfl hC' hE',hg.mono ?_ hC hE le_rfl hC' hE'⟩
  · exact fun x _ => add_nonneg ((NonGaussian.Mesh.input_of_free hν).positive i.n u x)
      (pow_nonneg (Singular.unit_pos hν a).le _)
  exact fun x _ => add_nonneg
    (mul_nonneg ((NonGaussian.Mesh.input_of_free hν).positive 2 v x)
      (Singular.profile_nonneg a k x))
    (mul_nonneg (mul_nonneg (sq_nonneg _) (Singular.growth_nonneg a k x)) (sq_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward
end
