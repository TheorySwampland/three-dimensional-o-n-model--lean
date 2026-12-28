module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Wick

/-! Passing the connected Wick bound to the heated point kernel.
All four cross-edges have the original field unit and are evaluated at
the same temperature as the covariance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Kernel

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram
open NonGaussian.Bridge.Arm (readCharge_inv freeState_dipole)
open Stress (position)
open Reheat (kernel)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing}
  {β : ℕ → ℝ} {P : FieldLaw 2} {r s : Spacing} {u : Shape} {x y : Point 2}

def bridge (P : FieldLaw 2) (r s : Spacing) (x y : Point 2) : ℝ :=
  kernel P (r.val • x - s.val • y)

theorem tendsto_cross (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ha : Vanishing a) (hb : ∀ᶠ i in atTop, β i ∈ Set.Ioc 0 betaChi)
    (h : HasFieldLimit atTop (fun i => law (XY.freeState (β i)) S (probeUnit ν S p) (a i)) P)
    (hs : r.val • x ≠ s.val • y) :
    Tendsto (fun k => cross (XY.freeState (β k)) (probeUnit ν S p) (a k) r s x y)
      atTop (𝓝 (bridge P r s x y)) := by
  let d (n : ℕ) := Collision.cell (mesh (a n) r) x - Collision.cell (mesh (a n) s) y
  have hx : Tendsto (fun n => position (a n) (d n)) atTop (𝓝 (r.val • x - s.val • y)) := by
    refine ((tendsto_position ha r (x := x) tendsto_const_nhds).sub
      (tendsto_position ha s (x := y) tendsto_const_nhds)).congr fun n => ?_
    funext i
    simp only [d, position, Pi.sub_apply, Int.cast_sub, mul_sub]
  refine (Reheat.tendsto_kernel hν hS hp ha hb h (sub_ne_zero.mpr hs) hx).congr' ?_
  filter_upwards [hb] with n hn
  rw [cross, edge, ← readCharge_inv, word, inv_div, freeState_dipole hn.1.le]

/-- The sign and cross-pairing upper bound on any separated quadruple. -/
theorem connected_wick (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ha : Vanishing a) (hb : ∀ᶠ i in atTop, β i ∈ Set.Ioc 0 betaChi)
    (h : HasFieldLimit atTop (fun i => law (XY.freeState (β i)) S (probeUnit ν S p) (a i)) P)
    (hi : Function.Injective (table r s u)) :
    let f := bridge P r s
    0 ≤ connected P r s u ∧ connected P r s u ≤
      (f u.1.1 u.2.1 * f u.1.2 u.2.2 + f u.1.1 u.2.2 * f u.1.2 u.2.1) / 2 := by
  have ht := tendsto_value hν hS hp ha hb h hi (v := fun _ => u) tendsto_const_nhds
  have h₁ : r.val • u.1.1 ≠ s.val • u.2.1 := hi.ne (show (0 : Fin 4) ≠ 2 by decide)
  have h₂ : r.val • u.1.2 ≠ s.val • u.2.2 := hi.ne (show (1 : Fin 4) ≠ 3 by decide)
  have h₃ : r.val • u.1.1 ≠ s.val • u.2.2 := hi.ne (show (0 : Fin 4) ≠ 3 by decide)
  have h₄ : r.val • u.1.2 ≠ s.val • u.2.1 := hi.ne (show (1 : Fin 4) ≠ 2 by decide)
  have hv := (((tendsto_cross hν hS hp ha hb h h₁).mul (tendsto_cross hν hS hp ha hb h h₂)).add
    ((tendsto_cross hν hS hp ha hb h h₃).mul (tendsto_cross hν hS hp ha hb h h₄))).div_const 2
  have hw := hb.mono fun k hk =>
    value_wick hk.1.le (probeUnit ν S p) (a k) r s u
  exact ⟨ge_of_tendsto ht (hw.mono fun _ h' => h'.1),
    le_of_tendsto_of_tendsto ht hv (hw.mono fun _ h' => h'.2)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Kernel
