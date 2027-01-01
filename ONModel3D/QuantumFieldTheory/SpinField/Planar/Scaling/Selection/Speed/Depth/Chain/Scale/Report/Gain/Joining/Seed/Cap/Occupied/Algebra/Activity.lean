module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Algebra.Interpret
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost.Correction

/-! At a real input, centring and the pressure correction commute
with interpretation on every admissible cluster, including when
some original activities have been suppressed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Interpret

open Finset Reference Translation.Vacuum
open Spherical.Pressure
open scoped Classical

variable {I X σ R : Type} [CommRing R] [Algebra ℝ R] {z : σ → R}
    {G : Gas I} {S : Finset I} {d : I → ℕ} {U : I → Finset X} {N : X → Finset X}
    {a : I → ℝ} {B : ℝ} {r : I → ℕ} {f : I → MvPolynomial σ ℂ} {g : I → R}

def centered (G : Gas I) (a : I → ℝ) (g : I → R) : Atom I → R
  | .inl i => g i - algebraMap ℝ R (a i)
  | .inr t => algebraMap ℝ R (Cost.adjustment G a t)

def component (G : Gas I) (S : Finset I) (a : I → ℝ) (g : I → R) :=
  part G S (centered G a g)

variable (h : Local G S U N d B (fun i => (a i:ℂ))) (hr : Set.InjOn r ↑S)
    (hf : ∀ i ∈ S, Interpret z (f i) (g i))

include h hr hf

theorem atom {i : Atom I} (hi : i ∈ atoms G S) :
    Interpret z (entry G r (fun k => (a k:ℂ)) f i) (centered G a g i) := by
  cases i with
  | inl i =>
    exact (hf i (inl_mem_disjSum.mp hi)).sub (scalar z _)
  | inr t =>
    have ht := mem_powerset.mp (mem_filter.mp (inr_mem_disjSum.mp hi)).1
    rw [entry,Cost.real_correction h hr ht]
    exact scalar z _

theorem activity (u : Finset (Atom I)) :
    Interpret z (Translation.Vacuum.activity G r S (fun k => (a k:ℂ)) f u)
      (component G S a g u) := by
  unfold Translation.Vacuum.activity component part
  split
  next he => exact prod fun i hi => atom h hr hf (he.subset hi)
  exact zero _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Interpret
end
