module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical.Box
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Expand

/-! Translate the second public reading without selecting a subsequence of mesh calibrations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical

open Critical NonGaussian MeasureTheory Filter Collision QFTInfra.Foundation Stress

open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Shear.Net.Law

open scoped Topology

open QFTInfra.Lattice.MaximalCorrelation renaming translate → shiftSpin

private theorem base (ν : Grid.Law) (V : Selection.Observation.Estimate.Discrete.Raw)
    (v : Site) (i j l : Fin 3) :
    (∫ σ, V (shiftSpin 0 σ) i j * V (shiftSpin v σ) l j ∂ν.toMeasure) =
      Pair.cross ν V j i l v := by
  have he (σ : SpinConfiguration 2) : shiftSpin 0 σ = σ := by
    funext y
    change σ (0 + y) = σ y
    rw [zero_add]
  simp_rw [he]
  rfl

def localWindow (W : Grid.Window) (Q : FieldLaw 2) (ε : ℝ) : Grid.Window :=
  Limit.window W (Real.sqrt (ε^3 * mass Q ε))⁻¹

variable {ν : Grid.Law} {Q : FieldLaw 2} {S : LatticeFamily} {p : RealTest}
    {n : ℕ → ℕ} {a : Spacing} {M : ℝ}

theorem cross_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hn : Tendsto n atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (Response.mesh (n i))) atTop (𝓝 Q))
    (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ))
    (hg : 4 ≤ (k:ℝ)) (hM : 1 ≤ M) (j i l : Fin 3)
    {v : ℕ → Site} {x : Point 2}
    (hv : Tendsto (fun u => position (Response.mesh (n u)) (v u)) atTop (𝓝 x)) :
    let V := fun u => Grid.Net.reading W ν H k ((n u:ℝ)*a.val) M
    Tendsto (fun u => (n u:ℝ)^6 * Pair.cross ν (V u) j i l (v u)) atTop
      (𝓝 (ordinary Q (localWindow W Q a.val) H k hk M a 0 x i j l j)) := by
  intro V
  let e := fun i => Response.mesh (n i)
  have he : Vanishing e := Response.mesh_vanishing.comp hn
  have hw : Tendsto (fun u => position (e u) 0) atTop (𝓝 0) := by
    have h (b : Spacing) : position b 0 = 0 := by ext; simp [position]
    simp only [h]
    exact tendsto_const_nhds
  have hℓ : ∀ᶠ u in atTop, 4 ≤ (n u:ℝ) * a.val :=
    ((tendsto_natCast_atTop_atTop.comp hn).atTop_mul_const a.property).eventually_ge_atTop 4
  have ha : ∀ᶠ u in atTop, (e u).val * ((n u:ℝ)*a.val) = a.val := by
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with u hu
    rw [show (e u).val = _ from Response.mesh_val hu,inv_mul_cancel_left₀ (by positivity)]
  have hc := (conversion hν hS hp hn hl a.property).2
  have hlim := Selection.probe_limit_of_tendsto hν hS hp he hl
  have ht := sample_limit W H k hk hν hS hlim he hℓ ha hc hg hM (v := fun _ => 0) hw hv i j l j
  refine ht.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with u hu
  rw [Response.mesh_val hu,inv_inv]
  exact congrArg ((n u:ℝ)^6 * ·) (base ν (V u) (v u) i j l)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical
end
