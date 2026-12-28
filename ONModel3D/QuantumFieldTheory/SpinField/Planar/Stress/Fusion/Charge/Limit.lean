module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Charge.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Charge.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Bound.Basic

/-!
# Convergence of charged lattice words

A representative may depend on the mesh for each point separately.
After expanding each charge the given real component limits apply to
the same tuple of mutually distinct points.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Charge

open Critical Critical.Interaction Scaling.Collision NonGaussian Filter
open QFTInfra.Foundation MeasureTheory StatisticalMechanics.PhaseDiagram
open NonGaussian.Harmonic.Spatial (point)
open Scaling.Collision.Ring (spinUnit)
open scoped Topology ComplexConjugate
open NonGaussian.Harmonic.Spatial (index grid_limit)
open NonGaussian.Harmonic.Magnetic (mesh)


/-- Real charged kernel, in the common magnetic unit. -/
def reading (K : Kernel 2) (c : ℝ) (P N : List (Point 2)) : ℝ :=
  ∑ l, coefficient (signs P.length N.length) l *
    (c ^ (P.length + N.length) * K _ l (Fin.append P.get N.get))

variable {ν : State} {z : UnitFn} {K : Kernel 2} {Δ c : ℝ}
    {P N : List (Point 2)} {x : ℕ → Point 2 → Site}

theorem representative_limit (y : Point 2) :
    Tendsto (fun k => point k (index k y)) atTop (𝓝 y) :=
  grid_limit tendsto_id tendsto_const_nhds

theorem Channel.site_limit (h : Channel ν z K Δ c)
    (hPN : (P ++ N).Nodup)
    (hx : ∀ y, Tendsto (fun k => point k (x k y)) atTop (𝓝 y)) :
    Tendsto (fun k => Cloud.site ν z k (P.map (x k)) (N.map (x k))) atTop
      (𝓝 (reading K c P N)) := by
  have hi : Function.Injective (Fin.append P.get N.get) := by
    rwa [← List.nodup_ofFn, List.ofFn_fin_append, List.ofFn_get, List.ofFn_get]
  have ht : Tendsto (fun k => position (mesh k) ∘ (x k ∘ Fin.append P.get N.get)) atTop
      (𝓝 (Fin.append P.get N.get)) :=
    tendsto_pi_nhds.mpr fun i => hx _
  simp only [site_expansion, reading]
  exact tendsto_finsetSum _ fun l _ =>
    (h.spin _ l _ hi _ (Harmonic.Magnetic.vanishing tendsto_id) _ ht).const_mul _

theorem Channel.swap (h : Channel ν z K Δ c) (hPN : (P ++ N).Nodup) :
    reading K c P N = reading K c N P := by
  have hs := h.site_limit hPN representative_limit
  have ht := h.site_limit (List.nodup_append_comm.mp hPN) representative_limit
  apply tendsto_nhds_unique hs
  refine ht.congr fun k => ?_
  rw [Cloud.site, Cloud.site, siteMoment_symm h.regular.free, add_comm]

theorem Channel.vacuum (h : Channel ν z K Δ c) : reading K c [] [] = 1 := by
  have ht := h.site_limit (P := []) (N := []) (by simp) representative_limit
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr fun k => by simp [Cloud.site, siteMoment])

theorem Channel.unbalanced (h : Channel ν z K Δ c) (hPN : (P ++ N).Nodup)
    (hne : P.length ≠ N.length) : reading K c P N = 0 := by
  refine tendsto_nhds_unique (h.site_limit hPN representative_limit)
    (tendsto_const_nhds.congr fun k => ?_)
  rw [Cloud.site, siteMoment_unbalanced h.regular.free (by simpa using hne)]
  simp

theorem Channel.pair (h : Channel ν z K Δ c) {a b : Point 2} (hab : a ≠ b) :
    reading K c [a] [b] = powerKernel Δ a b := by
  have ht := h.site_limit (P := [a]) (N := [b]) (by simp [hab]) representative_limit
  refine tendsto_nhds_unique ht ((h.grid a b hab _ (Harmonic.Magnetic.vanishing tendsto_id)
    _ _ (representative_limit a) (representative_limit b)).congr fun k => ?_)
  simp only [List.map_cons, List.map_nil, Cloud.site_pair h.regular.free]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Charge
end
