module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.End
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Instance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Separation

/-! # Applying both shell averages to the same panel

The two estimates use the same free law, pins and base heights.
The simultaneous perturbation changes the inner information only
through its first half and the outer information only through its
second half. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Height.Minimum Height.Distance
open scoped ProbabilityTheory ENNReal


open StatisticalMechanics.PhaseDiagram
open Critical.Interaction hiding radius
open Scaling.Equator.Window

namespace Band

section
variable {I : Type} {N : Nets} {ν : Grid.Law} {r L n : ℕ} {ω : Nets.Sample} {b : Bool}
    {c v : Site} {j : I → Nets.Label} {A : Finset I} {J : Finset Site}
    {m : ℝ} {E : ℝ≥0∞}

def sideInfo (N : Nets) (ν : Grid.Law) (r : ℕ) (ω : Nets.Sample) (b : Bool)
    (j : I → Nets.Label) (A : Finset I) (c : Site) (L : ℕ) (v : Site) (w : Point 2)
    (J : Finset Site) (a : Coefficient) (e : Bool) (u : Fin n → ℝ) : ℝ≥0∞ :=
  info ν c L v J e (table N ν r ω b j A c L v (boxSum ν (width L)) w a e u)

theorem sideInfo_le (hν : IsFreeBoundaryState betaChi ν) (p : Panel N r ω b j A c L v)
    (h : Space N b L n) (hJ : J ∈ pinsets v) (hL : 1 ≤ L)
    (hl : m ≤ unitDose N ν b (boxSum ν (width L)))
    (hu : unitDose N ν b (boxSum ν (width L)) ≤ m^3)
    (hs : Offered ν n maxWeight (margin n) m (width L) E)
    (w : Point 2) {a : Coefficient} (ha : baseRange a) (e : Bool) :
    (∫⁻ u in cube (Fin n), sideInfo N ν r ω b j A c L v w J a e u) ≤ E := by
  have hx := (Threshold.boxSum_pos hν (width L)).le
  have ht := motion hν p h hx w ha e
  have hw := hs (center c L v) (exterior 0) (unit e) (unit_eq e) _ hl hu
    _ _ _ _ (source_subset c L v e) (sink_disjoint c v hL e)
    (sink_subset c L v e) (pins_subset c L hJ) (pinsets_rect c L hJ)
    (support_subset p (A' := rows N ω c L v j A e) rows_subset) _ _ _ _ (layout n) ht
  simp only [sideInfo,info,law_eq]
  exact hw

end

section
variable {I : Type} {n : ℕ} (N : Nets) (ν : Grid.Law) (r : ℕ) (ω : Nets.Sample)
    (b : Bool) (j : I → Nets.Label) (A : Finset I) (c : Site) (L : ℕ) (v : Site)
    (J : Finset Site)

theorem info_eq (h : Space N b L n) (w : Point 2) (a : Coefficient)
    (e : Bool) (u t : Fin n → ℝ) :
    info ν c L v J e (whitePanel N ν r ω b j (rows N ω c L v j A e) (boxSum ν (width L))
      (profile N w (shifted (pairGroups N ω b c L v w n) a (Fin.append u t)))) =
      sideInfo N ν r ω b j A c L v w J a e (takeSide e u t) := by
  simp only [sideInfo,info,table]
  rw [read_equal h ν r ω j A c v _ w a e u t]

theorem innerInfo_pair (h : Space N b L n) (w : Point 2) (a : Coefficient)
    (u t : Fin n → ℝ) :
    innerInfo N ν r ω b j A c L v J
      (profile N w (shifted (pairGroups N ω b c L v w n) a (Fin.append u t))) =
      sideInfo N ν r ω b j A c L v w J a false u := by
  rw [innerInfo_eq]
  exact info_eq N ν r ω b j A c L v J h w a false u t

theorem outerInfo_pair (h : Space N b L n) (w : Point 2) (a : Coefficient)
    (u t : Fin n → ℝ) :
    outerInfo N ν r ω b j A c L v J
      (profile N w (shifted (pairGroups N ω b c L v w n) a (Fin.append u t))) =
      sideInfo N ν r ω b j A c L v w J a true t := by
  rw [outerInfo_eq]
  exact info_eq N ν r ω b j A c L v J h w a true u t

end

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block
end
