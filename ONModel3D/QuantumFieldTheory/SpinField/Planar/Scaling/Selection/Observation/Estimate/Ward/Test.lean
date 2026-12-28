module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Exact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Control

/-! # The common partition as a finite magnetic test -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Equator.Trace.Difference (delta spike pair thicken loop frame)
open Stress.Fixed.Construction.Displacement renaming step → axisStep

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r : ℕ}
    {a : Spacing} {B : ℝ} {U : Discrete.Raw}
    {l : Fin n → Fin 2} {x : Fin n → Site}

open Discrete (Window)
open Discrete.Cover (Layout cut)

variable {m M : ℕ} {H : (Fin n → Site) → ℕ} {W : Window n}
    {X : Finset (Fin n → Site)} {w : (Fin n → Site) → ℝ}

open Discrete (price)
open Discrete.Cover (Plateau Flow Template partition)

variable {b : Template} {G : (Fin n → Site) → ℝ} {t₀ t κ L C E : ℝ}

def field (a : Spacing) (H : (Fin n → Site) → ℕ) : Flow n :=
  fun x => flow a (H x) x

theorem plateau (a : Spacing) (h : Layout m (H x) M x) :
    Plateau a (H x) x (field a H x) :=
  fun _ j _ hy => flow_near a h hy j

def window (a : Spacing) (m M : ℕ) (hM : 0 < M) (hn : 0 < n)
    (H : (Fin n → Site) → ℕ) : Window n :=
  Discrete.Cover.window a m M hM hn (field a H)

theorem test (hν : IsFreeBoundaryState betaChi ν)
    (hU : Construction.Mesh.Local ν U r B) (hn : 0 < n) (hM : 0 < M)
    (hw : ∀ x, w x ≠ 0 → x ∈ X) (h : ∀ x ∈ X, Layout m (H x) M x)
    (he : |total ν a U l w H M| ≤ 2 * a.val * (C * E))
    (hc : Discrete.Common.Control (partition a m M b) (window a m M hM hn H)
      ν U l X G t₀ t κ Discrete.Cover.interval L C E) :
    Singular.Test (partition a m M b) ν U l X w G (price U)
      t₀ t κ Discrete.Cover.interval L C E := by
  refine ⟨window a m M hM hn H,fun x hx => ?_,?_,hc⟩
  · exact (h x hx).coordinates a hn (field a H) b
  exact (bound_iff (W := window a m M hM hn H) hν hU hw h
    (fun _ _ => rfl) (fun _ _ => rfl) l).mpr he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward
end
