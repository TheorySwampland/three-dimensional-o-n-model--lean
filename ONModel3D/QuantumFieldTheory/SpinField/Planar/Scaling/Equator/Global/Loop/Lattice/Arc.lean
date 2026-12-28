module

public import UniqueCFT.Entropy.Loop.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Tube

/-! Sweep the disk on one common lattice. The parts added to either
end are sampled with the same displacement and rotation as the base.
The formula also applies to a single disk as base. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Lattice

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Geometry UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.ArcLoop


variable {S : Finset Sweep.Site → ℝ} {d r x u y : ℝ}

def ends (d r x u y : ℝ) : Segment ℂ :=
  pair (region d r 0 (x+u)) (region d r x (x+u+y))

def charge (S : Finset Sweep.Site → ℝ) (d r x u y : ℝ) : ℝ :=
  (ends d r x u y).info (planeReading S)

theorem charge_nonneg (hs : Submodular S) (d r x u y : ℝ) :
    0 ≤ charge S d r x u y :=
  pair_nonneg hs (window _ _ _ _) (window _ _ _ _)

theorem charge_eq (S : Finset Sweep.Site → ℝ) (h : Gap d r)
    (hx : 0 ≤ x) (hu : 0 ≤ u) (hy : 0 ≤ y) (ht : x+u+y ≤ π + π/2) :
    charge S d r x u y =
      entropy S d r (x+u) + entropy S d r (u+y) - entropy S d r u - entropy S d r (x+u+y) := by
  have hx' := le_add_of_nonneg_right (a := x) hu
  have hu' := le_add_of_nonneg_right (a := x+u) hy
  rw [charge, ends, Segment.info, conditional, pair_both, pair_left, pair_right, pair,
    h.inter hx hx' hu' (by rwa [sub_zero]), overlap_union d r hx hx' hu',
    planeReading_eq (window _ _ _ _), planeReading_eq (window _ _ _ _),
    planeReading_eq (window _ _ _ _), planeReading_eq (window _ _ _ _),
    entropy_eq S d r x (x+u+y), entropy_eq S d r x (x+u), add_sub_cancel_left,
    show x+u+y-x = u+y by ring]
  rfl

theorem info_eq (S : Finset Sweep.Site → ℝ) {H U V : Set ℂ}
    (hh : Sweep.Window H) (hl : Sweep.Window U) (hr : Sweep.Window V) :
    conditional (planeReading S) H U V =
      ∫ ω, cmi S (sites ω U) (sites ω H) (sites ω V) ∂Sweep.law := by
  have ha := integrable_sites S (hh.union hl)
  have hb := integrable_sites S (hh.union hr)
  have hc := integrable_sites S hh
  have hd := integrable_sites S ((hh.union hl).union hr)
  rw [conditional, planeReading_eq (hh.union hl), planeReading_eq (hh.union hr),
    planeReading_eq hh, planeReading_eq ((hh.union hl).union hr)]
  unfold Sweep.average
  have hab := ha.add hb
  have habc := hab.sub hc
  simp only [Pi.add_def,Pi.sub_def] at hab habc
  rw [← integral_add ha hb, ← integral_sub hab hc, ← integral_sub habc hd]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  simp only [sites_union (hh.union hl).bounded hr.bounded, sites_union hh.bounded hl.bounded,
    sites_union hh.bounded hr.bounded, cmi, Finset.union_comm (sites ω U) (sites ω H)]

theorem sample (S : Finset Sweep.Site → ℝ) (d r x u y : ℝ) :
    let q := ends d r x u y
    charge S d r x u y =
      ∫ ω, cmi S (sites ω q.left) (sites ω q.base) (sites ω q.right) ∂Sweep.law := by
  have ha := window d r 0 (x+u)
  have hb := window d r x (x+u+y)
  exact info_eq S (ha.inter hb) (ha.sdiff hb) (hb.sdiff ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Lattice
end
