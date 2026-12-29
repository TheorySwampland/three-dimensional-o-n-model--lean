module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Route.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ.Positive
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Lattice

/-!
# Transfer one bond step to the full lattice

Both neighboring characters use one exhaustion, with the chosen
bond retained inside every finite graph. Limits are taken at the
critical coupling and the same exterior character tests both steps.
-/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Route

open StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open Thermal Thermal.Heat Thermal.Bond.Single.Germ
open NonGaussian (betaChi)
open NonGaussian.Bridge.Arm (readCharge readCharge_inv relabel)
open NonGaussian.Bridge.Separation (bond projection tendsto_full)
open MeasureTheory Filter
open scoped Topology

variable {ν : Bond.State} {δ C : ℝ}

private theorem mark_limit (B : Finset LatticeBond) (p r : Charge Site) :
    Tendsto (fun n => mark (Lattice.row B betaChi 0 n 0) p r) atTop
      (𝓝 (mark (readCharge (freeState betaChi)) p r)) := by
  have ht (a : Charge Site) :
      Tendsto (fun n => Lattice.row B betaChi 0 n 0 a) atTop
        (𝓝 (readCharge (freeState betaChi) a)) := by
    simpa only [Lattice.row,zero_mul,sub_zero] using
      tendsto_full (β := betaChi) B NonGaussian.Threshold.betaChi_pos.le a
  exact (((ht (p*r)).add (ht (p/r))).div_const 2).sub ((ht p).mul (ht r))

private theorem edge_step (hd : δ < 1) (h : FiniteStep betaChi δ C)
    (p r : Charge Site) (e : LatticeBond) :
    let w := readCharge (freeState betaChi)
    let z := sourcePair e.1 (target e)
    let b := C * ((mark w p r)^(1-δ) + (mark w p z)^(1-δ))
    mark w p (r*z) ≤ b ∧ mark w p (r/z) ≤ b := by
  intro w z b
  let B : Finset LatticeBond := {e}
  let i : ↥B := ⟨e,Finset.mem_singleton_self _⟩
  have hc (n : ℕ) :=
    h (Lattice.graph B n).charge (relabel (projection B n) p) (relabel (projection B n) r)
      (Lattice.inclusion B n i)
  have he (n : ℕ) : relabel (projection B n) z =
      (Lattice.graph B n).charge (Lattice.inclusion B n i) :=
    Lattice.edge B n i
  have hu (n : ℕ) :
      let g := Lattice.row B betaChi 0 n 0
      let a := C * ((mark g p r)^(1-δ) + (mark g p z)^(1-δ))
      mark g p (r*z) ≤ a ∧ mark g p (r/z) ≤ a := by
    simpa only [Lattice.row,zero_mul,sub_zero,mark,map_mul,map_div,he] using hc n
  have hb := (((mark_limit B p r).rpow_const (p := 1-δ) (.inr (sub_nonneg.mpr hd.le))).add
    ((mark_limit B p z).rpow_const (p := 1-δ) (.inr (sub_nonneg.mpr hd.le)))).const_mul C
  exact ⟨le_of_tendsto_of_tendsto (mark_limit B p (r*z)) hb (.of_forall fun n => (hu n).1),
    le_of_tendsto_of_tendsto (mark_limit B p (r/z)) hb (.of_forall fun n => (hu n).2)⟩

private theorem mark_pair (ν : Bond.State) (p q x y : Site) :
    mark (readCharge ν) (sourcePair x y) (sourcePair p q) =
      mixedCov ν (link p q) (link x y) := by
  rw [mixedCov_charge,mark,mul_comm (sourcePair x y) (sourcePair p q),
    ← readCharge_inv ν (sourcePair x y / sourcePair p q),inv_div,
    mul_comm (readCharge ν (sourcePair x y))]

theorem step (hν : IsFreeBoundaryState betaChi ν) (hd : δ < 1) (h : FiniteStep betaChi δ C) :
    Step ν δ C := by
  rw [free_unique hν NonGaussian.Threshold.free_at_chi]
  intro p q e x y _
  have hh := edge_step hd h (sourcePair x y) (sourcePair p q) e
  dsimp only at hh ⊢
  rw [← link_step,← mark_pair,← mark_pair,← mark_pair,← mark_pair]
  constructor
  · intro he
    subst q
    rw [show sourcePair p (target e) = sourcePair p e.1 * sourcePair e.1 (target e)
      from (div_mul_div_cancel ..).symm]
    exact hh.1
  intro he
  subst q
  rw [show sourcePair p e.1 = sourcePair p (target e) / sourcePair e.1 (target e)
    from (div_div_div_cancel_right ..).symm]
  exact hh.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Route
