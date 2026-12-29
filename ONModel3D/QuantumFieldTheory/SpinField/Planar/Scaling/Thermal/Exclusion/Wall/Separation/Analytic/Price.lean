module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Outside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Widths
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Replace

/-! A single fixed-width estimate per physical insertion suffices.
The stress budget uses its true degree three, so it pays exactly
the nearest-neighbor inverse cube needed for packing. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel

open Filter QFTInfra.Foundation
open scoped Topology
open Stress.Fixed (IsBoundedObservable prediction)
open Delete.Exterior.Packing (radius radius_pos weight)
open Delete.Exterior.Packing renaming sites → insertionSites
open Delete.Exterior.Motion (Prices)

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ}
    {o v : Point 2} {r t A B C : ℝ} {p d : ℕ}
    {X Y W : ι → Stress.Fixed.Observable} {s : Marks}
    {T : Fin (insertionSites s).card → ι → Stress.Fixed.Observable}
    {x : ι → Fin ((insertionSites s).card+2) → Site}

theorem sample (hn : Tendsto N l atTop) (hr : 0 < r) (hr' : r ≤ 1)
    (ht : |t| ≤ r) (hs : Within shell s) (hv : 100*r ≤ dist o v)
    (hl : ∀ y z, r/2 * dist y z ≤ dist (travel o r t y) (travel o r t z))
    (e : Fin (insertionSites s).card ≃ ↥(insertionSites s))
    (hw : Away l N W o v r) (hx : ∀ k, Tendsto (fun i => scale (N i) (x i k))
      l (𝓝 (location e o v r t k))) (hX : Widths l N p A X) (hY : Widths l N d B Y)
    (hT : ∀ j, Widths l N 3 C (T j)) :
    ∀ᶠ i in l, Sample (W i) s (C/(r/100)^3) (max (A/(r/100)^p) (B/(r/100)^d))
      (value (W i) (x i) (join (X i) (Y i) (fun j => T j i))) := by
  let R := aperture e r
  have hp (k) : 0 < R k := (aperture_bound hr e k).1
  have hu (k) : R k ≤ 1 := (aperture_bound hr e k).2.trans (by linarith)
  have h₀ : 0 < r/100 := by positivity
  have h₁ : r/100 ≤ 1 := by linarith
  filter_upwards [hX _ h₀ h₁,hY _ h₀ h₁,
    eventually_all.mpr fun j => hT j _ (hp j.succ.succ) (hu j.succ.succ),
    scaled_steps hn hp,scaled_apart hn hp (separated hr ht e hs hv hl) hx,
    hw.exterior hn hr ht hs hx] with i hi hj hk hq ha he
  let q := fun k => ⌊R k*N i⌋₊
  let Z := join (X i) (Y i) (fun j => T j i)
  have hf (k) : IsBoundedObservable (Z k) ∧ DependsOn (Z k) (box (q k) : Set Site) := by
    cases k using Fin.cases with
    | zero => exact ⟨hi.1,hi.2.1⟩
    | succ k =>
      cases k using Fin.cases with
      | zero => exact ⟨hj.1,hj.2.1⟩
      | succ k =>
        simp only [Z,join,Fin.cons_succ]
        exact ⟨(hk k).1,(hk k).2.1⟩
  refine ⟨x i,q,Z,hq,ha,fun k => (hf k).1,fun k => (hf k).2,he,?_,?_,?_,rfl⟩
  · exact ((le_div_iff₀' (pow_pos h₀ p)).mpr hi.2.2).trans (le_max_left ..)
  · exact ((le_div_iff₀' (pow_pos h₀ d)).mpr hj.2.2).trans (le_max_right ..)
  refine ⟨e,fun j => ?_⟩
  have hprice := (le_div_iff₀' (pow_pos (hp j.succ.succ) 3)).mpr (hk j).2.2
  simp only [Z,q,join,Fin.cons_succ]
  refine hprice.trans_eq ?_
  simp only [R,aperture,join,Fin.cons_succ,Delete.Exterior.Packing.weight,mul_pow,inv_pow,div_eq_mul_inv,mul_inv]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel
