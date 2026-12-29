module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Cavity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Vertical

/-! A new column may be sampled on a finer filter than the
unchanged external test. This allows an independent physical
mesh for each directional derivative of the stress. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel.Experiment

open Filter QFTInfra.Foundation
open scoped Topology
open Stress.Fixed renaming Observable → Probe
open Stress.Fixed.Gap.Report renaming Test → TestBound

variable {ι κ : Type*} {l : Filter ι} {V : Ultrafilter κ} {Z : Experiment ι}
    {A B C : ℝ} {p d : ℕ} {s : Marks} {t : ℝ} {v : Point 2}
    {I : κ → ι} {R : κ → Probe}

def column (Z : Experiment ι) (s : Marks) (t : ℝ) (I : κ → ι) (R : κ → Probe)
    (v : Point 2) (z : κ) :=
  value (Z.W (I z)) (Z.inlet s t v (I z))
    (Fin.cons (R z) (Z.letters s (I z)) : Fin (s.length+2+1) → Probe)

def response (Z : Experiment ι) (V : Ultrafilter κ) (s : Marks) (t : ℝ)
    (I : κ → ι) (R : κ → Probe) (v : Point 2) :=
  limUnder (V : Filter κ) (Z.column s t I R v)

theorem Fits.column_price (h : Z.Fits l p d A B C)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hI : Tendsto I (V : Filter κ) l) (hR : Walk.Priced (V : Filter κ) (Z.N ∘ I) R)
    (s : Marks) (k : Fin (s.length+2+1)) :
    Walk.Priced (V : Filter κ) (Z.N ∘ I) (fun z =>
      (Fin.cons (R z) (Z.letters s (I z)) : Fin (s.length+2+1) → Probe) k) := by
  cases k using Fin.cases with
  | zero => exact hR
  | succ k =>
    simp only [Fin.cons_succ]
    obtain ⟨n,D,hD,hd⟩ := h.priced hA hB hC s k
    exact ⟨n,D,hD,fun r hr hu => hI.eventually (hd r hr hu)⟩

theorem Fits.column_limit (h : Z.Fits l p d A B C)
    (hb : Current.BoundedTwist) (hw : ∀ i, TestBound (Z.W i) 1)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hI : Tendsto I (V : Filter κ) l) (hR : Walk.Priced (V : Filter κ) (Z.N ∘ I) R)
    (hd : Distinct s) (hi : Within shell s) (ht : Z.RegularTime t)
    (hv : v ∈ Z.free s t) :
    Tendsto (Z.column s t I R v) (V : Filter κ) (𝓝 (Z.response V s t I R v)) := by
  obtain ⟨r,hr,hu,hv'⟩ := h.inlet_clear hd hi ht hv
  exact value_limit hb (h.grows.comp hI) (fun z => hw (I z))
    (h.column_price hA hB hC hI hR s) hr hu (hI.eventually hv')

theorem Fits.column_continuous (h : Z.Fits l p d A B C)
    (hb : Current.BoundedTwist) (hw : ∀ i, TestBound (Z.W i) 1)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hI : Tendsto I (V : Filter κ) l) (hR : Walk.Priced (V : Filter κ) (Z.N ∘ I) R)
    (hd : Distinct s) (hi : Within shell s) (ht : Z.RegularTime t) :
    ContinuousOn (Z.response V s t I R) (Z.free s t) := by
  intro x hx
  obtain ⟨r,hr,hu,hv'⟩ := h.inlet_clear hd hi ht hx
  apply ContinuousAt.continuousWithinAt
  refine continuous_value (z := fun y a => Z.inlet s t y (I a))
    (p := fun y => (Fin.cons y (Z.site s t) : Fin (s.length+2+1) → Point 2))
    hb (h.grows.comp hI) (fun z => hw (I z)) (h.column_price hA hB hC hI hR s)
    hr hu (hI.eventually hv') ?_ (.of_forall fun y k => (h.inlet_limit s t y k).comp hI) ?_
  · intro k
    cases k using Fin.cases with
    | zero => exact continuousAt_id
    | succ k =>
      simp only [Fin.cons_succ]
      exact continuousAt_const
  filter_upwards [(Z.open_free s t).eventually_mem hx] with y hy
  exact h.column_limit hb hw hA hB hC hI hR hd hi ht hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel.Experiment
end
