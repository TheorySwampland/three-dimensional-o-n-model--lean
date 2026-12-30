module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element.Track
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element.Table
import Mathlib.Tactic.Linarith

/-! The limiting integrand at separated points, in the normalization of
the test words. The convergence holds for moving test points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element

open Critical Filter MeasureTheory NonGaussian Metric QFTInfra.Foundation
open Selection.Network.Mobius (Table)
open Axis.Purity.Insert (Grid)
open Collision (rounded)
open scoped Topology

variable {m n : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {t : ℕ → ℝ} (g : Grid hν U t)

def coefficient (Q : FieldLaw 2) (m n : ℕ) (l : Fin (m+n) → Fin 2)
    (Z : Table) (z : ℂ) (a b : ℝ) (x : Config 2 (m+n)) : ℝ :=
  Real.sqrt (line Q 1) ^ (m+n) * Table.value (normalizedKernel Q)
    (Table.monic l (marks m n z a b x) * Table.place (clockPoint a) Z)

theorem grid_limit {f : Fin m → RealTest} {q : Fin n → RealTest}
    (hf : Admissible f) (hq : Admissible q) (l : Fin (m+n) → Fin 2)
    {Z : Table} {δ a b : ℝ} (hδ : 0 ≤ δ) (hZ : Z ∈ Table.Clean (ball 0 δ))
    (ha : 16*δ < a) (hb : 16*δ < b) (z : ℂ)
    {x : Config 2 (m+n)} (hx : x ∈ boxOf (Fin.append f q)) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {y : ℕ → Config 2 (m+n)}
    (hy : Tendsto (fun i => rounded (g.a (φ i)) ∘ y i) atTop (𝓝 x)) :
    Tendsto (fun i => gridMoment g m n l Z z a b (φ i) (y i)) atTop
      (𝓝 (coefficient g.Q m n l Z z a b x)) := by
  obtain ⟨hi, hv⟩ := marks_safe hf hq hx z hδ ha hb
  have ha' : 0 ≤ a := by linarith
  have hb' : 0 ≤ b := by linarith
  have hc : g.Follows (center g a) :=
    g.follows_displaced g.follows_cell (g.track_time ha')
  have hd := sites_limit g hφ z ha' hb' (y := y) (x := x) (tendsto_pi_nhds.mp hy)
  exact weighted_limit hν g.raw g.probe (g.vanishing.comp hφ) (g.limit.comp hφ)
    l hi hv hd (Table.clean_place (clockPoint a) hZ)
    (π := center g a ∘ φ) (fun w _ => (hc w (Set.mem_univ _)).comp hφ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element
end
