module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Singular.Joint

/-! # One partition for the signed magnetic word and its reference pair -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Equator.Trace.Difference (delta spike pair thicken loop frame)
open Stress.Fixed.Construction.Displacement renaming step → axisStep

open Speed (spacing exponential)
open Discrete (Raw price signal changeError testError)
open Discrete.Cover (Layout Template partition levels)
open Tail (points nodes pairWeight scale)
open Contact (width width_bounds)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {p : RealTest}
    {U : ℝ → Raw} {t₀ α d ε A B ξ γ κ τ L C σ t : ℝ}
    {m M r : ℕ} {D : ℝ} {i : Separate.Test}
    {u : Fin i.n → Fin 2} {v : Fin 2 → Fin 2}
    {f : Singular.Weight i.n} {g : Singular.Weight 2}
    {b : Template} {H : (Fin i.n → Site) → ℕ} {J : (Fin 2 → Site) → ℕ}

theorem joint (hν : IsFreeBoundaryState betaChi ν)
    (hU : Construction.Mesh.Local ν (U t) r D) (hn : 0 < i.n)
    (hM : 0 < M) (hq : 0 < width ξ σ t)
    (hf : ∀ x ∈ points ν (spacing t) i, Layout m (H x) M x)
    (hg : ∀ x ∈ nodes ν (spacing t) (scale ξ σ t) p (width ξ σ t), Layout m (J x) M x)
    (hd : ∀ k ∈ levels (spacing t) m M, ∀ s ≥ t₀,
      |s - t| ≤ k * Discrete.Cover.interval + L → price (U t - U s) s ≤ changeError α d ε B ξ t)
    (hw : |total ν (spacing t) (U t) i.l (weight ν (spacing t) i.f) H M| ≤
      2 * (spacing t).val * (C * testError α d A B ξ γ t))
    (hp : |total ν (spacing t) (U t) (fun _ => 0)
      (pairWeight ν (spacing t) (scale ξ σ t) p (width ξ σ t)) J M| ≤
      2 * (spacing t).val * (C * testError α d A B ξ γ t))
    (h₁ : Discrete.Common.Control (partition (spacing t) m M b)
      (window (spacing t) m M hM hn H) ν (U t) i.l (points ν (spacing t) i)
      (f (spacing t) u) t₀ t κ Discrete.Cover.interval L C (testError α d A B ξ γ t))
    (h₂ : Discrete.Common.Control (partition (spacing t) m M b)
      (window (spacing t) m M hM (by decide : 0 < 2) J) ν (U t) (fun _ => 0)
      (nodes ν (spacing t) (scale ξ σ t) p (width ξ σ t)) (g (spacing t) v)
      t₀ t κ Discrete.Cover.interval L C (testError α d A B ξ γ t)) :
    Singular.Joint ν U p i f g t₀ α d ε A B ξ γ κ Discrete.Cover.interval L C σ t :=
  ⟨partition (spacing t) m M b,u,v,hd,
    test hν hU hn hM (fun _ hx => Tail.mem_points.mpr hx) hf hw h₁,
    test hν hU (by decide) hM (fun _ => pair_mem hq) hg hp h₂⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward
end
