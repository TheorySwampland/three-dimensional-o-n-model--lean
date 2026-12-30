module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Density.Square
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Point.Trim.Moment

/-! Approximation of a single monomial in mean square, uniformly in
the exterior free law. At a fixed resolution only finitely many moments
need to converge along the mesh sequence. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Density

open Critical Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Critical.Interaction (Kernel)
open Stress.Multiple.Expansion.Window (Block)
open Stress.Fixed.Gap.Report (Outside)
open Point.Trim (sample)
open Recovery.Strong.Mesh (field)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {z : Spacing → Spacing}
    {μ : FieldLaw 2} {K : Kernel 2} {a : ℕ → Spacing} {r : ℕ → ℕ} {R : ℝ}

theorem block (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hlim : HasFieldLimit atTop (fun i => law ν S z (a i)) μ)
    (hm : RepresentsCompactMoments μ K)
    (hgap : ∀ᶠ i in atTop, 16 * ((a i).val * (r i : ℝ)) < R)
    {b : Block} (hb : b.compact) (hout : ∀ j y, y ∈ tsupport ⇑(b.f j) → R < radius y)
    (p : ∀ k, Cover k) (hp : ∀ k, (p k).Fills b)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, ∀ᶠ i in atTop, ∀ q, (Outside q (r i) ∨ q = ν) →
      (∫ σ, (sample S z (a i) b σ - (p k).retained b (field S z (a i) σ)) ^ 2 ∂q.toMeasure) ≤ δ := by
  have hd : (b.join b).compact := Block.compact_join hb hb
  choose g hg hdom using fun j => Point.Trim.envelope _ (hd j)
  have ht := Cover.mass_zero (n := b.n) p hm hg
  filter_upwards [ht.eventually_lt_const hδ] with k hk
  have hs : Tendsto (fun i => (p k).mass (n := b.n) (law ν S z (a i)) g) atTop
      (𝓝 ((p k).mass (n := b.n) μ g)) := by
    exact tendsto_finsetSum _ fun u _ => tendsto_finsetSum _ fun v _ =>
      (hlim.2 _ (fun j => componentTest (N := 2) 0 ((p k).resolve (Fin.append u v) g j))).2.2
  filter_upwards [hgap,hs.eventually_lt_const hk] with i hi hs' q hq
  exact ((p k).square_le hν hS hq z hi hb (hp k) hout hg hdom).trans hs'.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Density
end
