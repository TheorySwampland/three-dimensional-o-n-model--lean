module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Seam.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Seam.Dilation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Uniform.Dilation
import Mathlib.Tactic.Linarith

/-! Each continuous face reading is supported on the corresponding
integer panel. Combining the six small deviations loses only a
finite sum, independent of the mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Seam

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation
open NonGaussian (betaChi)
open Thermal.Exclusion.Wall (vacuum Pair)
open Thermal.Exclusion.Wall.Separation (Annulus Window)
open Uniqueness (Realizes)
open scoped Topology BoundedContinuousFunction

variable {ι : Type} {l : Filter ι} {j : ι → ℕ} {u : ℕ → ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {M : FieldLaw 2} {t : ℝ}
    {v : SpinTest 2} {w : ℕ → SpinTest 2}

open Thermal.Exclusion.Wall.Separation.Patch (Valid Spin Reading Dominates)
open Thermal.Exclusion.Wall.Separation (fieldMeasure)

variable (h : Realizes ν S p u M) (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hj : Tendsto j l atTop) {Q : ι → Pair} {D : ι → Set Site}

open Thermal.Exclusion (sites mem_sites)
open Sample.Tilt (site cut spacing cut_le_site signal)
open Thermal.Dose.Uniform (phase)

variable {F G : ℕ → Annulus t} {g : Annulus t} {k : Face}

include h in
theorem on_sites (g : Annulus t) (i : ℕ) (x : Site)
    (hx : g.val (site (u i) x) ≠ 0) : x ∈ sites t (u i) := by
  have hh := g.property _ hx
  have he : ‖site (u i) x‖ = (u i:ℝ)⁻¹ * ‖x‖ := norm_sample_site (Window.mesh h i) x
  have hN : 0 < (u i : ℝ) := Nat.cast_pos.mpr (h.pos i)
  rw [he,← div_eq_inv_mul,le_div_iff₀ hN,div_le_iff₀ hN] at hh
  exact mem_sites.mpr ⟨by linarith [hh.1],hh.2⟩

include hS in
theorem panel_support (hs : Side k g) (ht : 0 < t) (i : ℕ) :
    DependsOn (sample h g.val i) (panel k t (u i) : Set Site) := by
  have hv : Along.Phase (panel k t (u i) : Set Site) (Tilt.signal h g i) := by
    refine Tilt.support h hS g i _ fun x hx => ?_
    have hm := on_sites h g i x hx
    have hh := hs _ hx
    rcases k with ⟨j,_|_⟩
    · change t/4 ≤ -site (u i) x j at hh
      change x ∈ minus j t (u i)
      refine Finset.mem_filter.mpr ⟨hm,?_⟩
      have hp : t/4 ≤ site (u i) (-x) j := by
        rw [site,Pi.neg_apply,Int.cast_neg,mul_neg]
        exact hh
      exact le_neg.mpr (cut_le_site (h.pos i) (by positivity) (-x) hp)
    change x ∈ plus j t (u i)
    exact Finset.mem_filter.mpr ⟨hm,cut_le_site (h.pos i) (by positivity) x hh⟩
  exact fun _ _ he => congrArg (fun z : ℂ => ‖z-1‖/2) (hv.support he)

include hν hS hp hj in
theorem Division.total (d : Division g F G) (ht : 0 < t) (hr : Regions l (u ∘ j) Q t) :
    Tendsto (fun z : ℕ × ι => ∑ k, ∫ σ, sample h (d.piece k z.1).val (j z.2) σ
      ∂(fieldMeasure (Q z.2)).toMeasure) (atTop.curry l) (𝓝 0) := by
  have ht' (k : Face) :
      Tendsto (fun z : ℕ × ι => ∫ σ, sample h (d.piece k z.1).val (j z.2) σ
        ∂(fieldMeasure (Q z.2)).toMeasure) (atTop.curry l) (𝓝 0) := by
    obtain ⟨v,hv⟩ := d.thin k
    exact hv.full h hν hS hp hj (hr k) fun n i => panel_support h hS (d.side k n) ht _
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ fun k _ => ht' k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Seam
end
