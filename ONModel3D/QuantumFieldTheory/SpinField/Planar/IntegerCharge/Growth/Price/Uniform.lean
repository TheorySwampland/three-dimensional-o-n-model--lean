module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price.Definition

/-! Joint convergence of two moving sites along the chosen tail gives
one pair of neighborhoods valid for every site on the same tail. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price

open Filter NonGaussian Scaling QFTInfra.Foundation
open Harmonic.Spatial (point)
open Scaling.Collision.Ring (link)
open Scaling.FirstZero.Return (Tail)
open Scaling.FirstZero.Orbit (reading)
open scoped Topology

variable {ν : History.State} (A : Sample.Family ν) (U : Tail) {x y : Point 2}

theorem kernel_eq_reading (hx : x ≠ y) :
    kernel (profile A U) x y = reading (A.F U) 1 x y :=
  ((A.sample U).radial 1 hx).symm

theorem link_near (hx : x ≠ y) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in (U.val : Filter ℕ), ∀ i j : Site,
      dist (point n i) x ≤ δ → dist (point n j) y ≤ δ →
      |link ν A.z n i j - kernel (profile A U) x y| ≤ ε := by
  let v : ℕ × Site × Site → ℕ := Prod.fst
  let pair (a : ℕ × Site × Site) := (point a.1 a.2.1, point a.1 a.2.2)
  let L := comap v (U.val : Filter ℕ) ⊓ comap pair (𝓝 (x,y))
  have hv : Tendsto v L (U.val : Filter ℕ) := tendsto_comap.mono_left inf_le_left
  have hp : Tendsto pair L (𝓝 (x,y)) := tendsto_comap.mono_left inf_le_right
  have hl := Sample.point (A.sample U) hx hv (i := fun a => a.2.1) (j := fun a => a.2.2)
    hp.fst_nhds hp.snd_nhds
  rw [← kernel_eq_reading A U hx] at hl
  have hb := ((basis_sets (U.val : Filter ℕ)).comap v).inf
    ((Metric.nhds_basis_closedBall (x := (x,y))).comap pair)
  obtain ⟨⟨s,δ⟩,⟨hs,hδ⟩,hh⟩ := hb.eventually_iff.mp (Metric.tendsto_nhds.mp hl ε he)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hs] with n hn i j hi hj
  have hm : pair (n,i,j) ∈ Metric.closedBall (x,y) δ :=
    Metric.mem_closedBall.mpr (by rw [Prod.dist_eq]; exact max_le hi hj)
  have ht := hh (x := (n,i,j)) ⟨hn,hm⟩
  rw [Real.dist_eq] at ht
  exact ht.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price
