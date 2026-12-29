module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Second
public import Mathlib.Topology.Ultrafilter

/-! Only the sum of the initial coordinate responses needs a Ward
identity. Each individual first difference is bounded and hence has
an ultralimit on the same lattice filter. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Walk

open Filter
open scoped Topology

variable {ι : Type*} {U : Ultrafilter ι} {N : ι → ℝ} {g : ℝ → ι → ℝ} {t D B F : ℝ}
    {n : ℕ} {X : ι → (Fin n → ℤ) → ℝ} {p : ℝ → ι → Fin n → ℤ} {a v : Fin n → ℝ}

theorem center (hn : Tendsto N (U : Filter ι) atTop) (hd : 0 ≤ D)
    (hp : ∀ᶠ u in 𝓝 t, ∀ i, Tendsto (fun j => (p u j i:ℝ)/N j)
      (U : Filter ι) (𝓝 (a i + (u-t)*v i)))
    (he : ∀ᶠ u in 𝓝 t, Tendsto (fun j => X j (p u j) - g u j) (U : Filter ι) (𝓝 0))
    (hh : Second (U : Filter ι) N X p t D)
    (hb : ∀ᶠ j in (U : Filter ι), ∀ i, |step (N j) (X j) i (p t j)| ≤ B)
    (hw : Tendsto (fun j => ∑ i, v i * step (N j) (X j) i (p t j))
      (U : Filter ι) (𝓝 F)) :
    Response (U : Filter ι) N g t F := by
  let w := fun i => limUnder (U : Filter ι) (fun j => step (N j) (X j) i (p t j))
  have hm (i) : Tendsto (fun j => step (N j) (X j) i (p t j))
      (U : Filter ι) (𝓝 (w i)) := by
    have hs : Set.Icc (-B) B ∈ U.map (fun j => step (N j) (X j) i (p t j)) :=
      Ultrafilter.mem_map.mpr (hb.mono fun _ h => abs_le.mp (h i))
    obtain ⟨x,_,hx⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hs
    exact tendsto_nhds_limUnder ⟨x,hx⟩
  exact ⟨n,X,p,a,v,w,hp,he,hh.edges hd hn hp hm,
    tendsto_nhds_unique (tendsto_finsetSum _ fun i _ => (hm i).const_mul (v i)) hw⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Walk
