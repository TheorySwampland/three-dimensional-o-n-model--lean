module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Lattice
import NonzeroQFT.EuclideanCutoff
import Mathlib.Tactic.FieldSimp

/-! Estimates uniform over the observation centres in a row.
The last estimate controls all links with separation at most the
given cutoff, even when a lattice site is repeated. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Critical Filter NonGaussian StatisticalMechanics.PhaseDiagram QFTInfra.Foundation
open Decay.Flat (mesh mesh_vanishing)
open Reheat (profile)
open IntegerCharge.Growth.Price (Shape envelope)
open Collision.Ring
open Harmonic.Spatial (point unit unit_pos point_sub)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (translationSite tendsto_latticePoint_translationSite)
open scoped Topology

variable {b : ℕ → Band} {u : ℕ → ℕ} {P : FieldLaw 2} {r D c δ ε : ℝ}

theorem lattice_near (hu : Tendsto u atTop atTop)
    (hl : HasFieldLimit atTop (fun i => row (b i) (u i)) P) (ho : Origin D P)
    {X Y : Point 2} (hXY : X ≠ Y) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ i j : Site,
      dist (point (u n) i) X ≤ δ → dist (point (u n) j) Y ≤ δ →
      |link (XY.freeState (b n)) (rowUnit (b n)) (u n) i j -
        profile P (Interaction.radius (X-Y))| < ε := by
  let a n := mesh (u n)
  let v n := translationSite (a n).val (X-Y)
  have hf := mesh_vanishing hu
  have hb : Reheat.BoxBound (fun i => XY.freeState (b i)) a (fun i => rowUnit (b i)) 1 :=
    Eventually.of_forall fun i => ⟨input (b i), by rw [one_mul]; rfl⟩
  have hx : Tendsto (fun i => Stress.position (a i) (v i)) atTop (𝓝 (X-Y)) :=
    tendsto_latticePoint_translationSite (a := fun i => (a i).val)
      ⟨fun i => (a i).property, hf⟩ (X-Y)
  have hh := sub_ne_zero.mpr hXY
  obtain ⟨d,hd,hclose⟩ := Reheat.uniform_near one_pos hh (half_pos hε)
  have ht := point_limit hu hl hh hx
  rw [ho.radial hh] at ht
  refine ⟨d/2,half_pos hd,?_⟩
  filter_upwards [hclose hf hb hx,Metric.tendsto_nhds.mp ht _ (half_pos hε)] with n hn ht i j hi hj
  have hdist : dist (Stress.position (a n) (i-j)) (X-Y) ≤ d := by
    rw [show a n = mesh (u n) from rfl,position_eq,point_sub]
    exact (dist_sub_sub_le _ _ _ _).trans ((add_le_add hi hj).trans_eq (add_halves d))
  rw [link,spinUnit_eq,← Real.dist_eq]
  exact (dist_triangle _ _ _).trans_lt (lt_of_lt_of_eq
    (add_lt_add_of_le_of_lt ((Real.dist_eq ..).trans_le (hn _ hdist)) ht) (add_halves ε))

private theorem sum_link {ν : Collision.State} {n : ℕ} {i : Site} {U : Finset Site}
    (hν : Active ν) (z : Collision.UnitFn) (hδ : 0 ≤ δ)
    (hU : ∀ j ∈ U, dist (point n i) (point n j) ≤ δ) :
    ∑ j ∈ U, link ν z n i j ≤ spinUnit z n ^ 2 * boxSum ν (reach n δ) := by
  have hs (j : Site) : twoPoint ν (i - j) = twoPoint ν (j - i) := by
    rw [← hν.twoPoint_neg (i-j),neg_sub]
  simp only [link,hs,← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  apply Critical.sum_spinTwoPoint_le hν.twoPoint_nonneg
  intro j hj
  rw [mem_box_reach_iff hδ,dist_comm]
  exact hU j hj

theorem lattice_row (hu : Tendsto u atTop atTop)
    (hv : Tendsto (fun i => (2 : ℝ)^(u i) * m (b i)) atTop (𝓝 0))
    (hl : HasFieldLimit atTop (fun i => row (b i) (u i)) P)
    (hD : 0 < D) (hc : 0 < c) (hd : Density D c) (hs : Shape (profile P)) (hr : 0 < r) :
    ∀ᶠ n in atTop, ∀ x : Point 2, ∀ i ∈ cube (u n) x r,
      avg (u n) x r (link (XY.freeState (b n)) (rowUnit (b n)) (u n) i) ≤
        (2/c * 4^3) * envelope (profile P) r := by
  have h₄ : 0 < 4*r := by positivity
  filter_upwards [hu.eventually (cube_near hr),lattice_box hu hv hl hD hc hd hs h₄]
    with n hnear hn x i hi
  have hd' (j : Site) (hj : j ∈ cube (u n) x r) :
      dist (point (u n) i) (point (u n) j) ≤ 4*r :=
    (dist_triangle_right _ _ x).trans
      ((add_le_add (hnear x i hi) (hnear x j hj)).trans_eq (by ring))
  have he := mul_le_mul_of_nonneg_left (sum_link (Active.band (b n)) (rowUnit (b n)) h₄.le hd')
    (pow_pos (unit_pos (u n)) 3).le
  rw [← mul_assoc] at he
  refine avg_le_of_scaled_sum hr (mul_nonneg (by positivity) (hs.envelope_pos hr).le) ?_
  have hf := hs.envelope_anti hr (show r ≤ 4*r by linarith only [hr])
  exact (he.trans hn).trans ((mul_le_mul_of_nonneg_left hf (by positivity)).trans_eq (by ring))

theorem lattice_diagonal (hu : Tendsto u atTop atTop)
    (hv : Tendsto (fun i => (2 : ℝ)^(u i) * m (b i)) atTop (𝓝 0))
    (hl : HasFieldLimit atTop (fun i => row (b i) (u i)) P)
    (hD : 0 < D) (hc : 0 < c) (hd : Density D c) (hs : Shape (profile P))
    (hr : 0 < r) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ (x : Point 2) (i : Site), avg (u n) x r
      (fun j => if dist (point (u n) i) (point (u n) j) ≤ δ then
        link (XY.freeState (b n)) (rowUnit (b n)) (u n) i j + 1 else 0) ≤
          max (2/c) 27 * (δ^3 / r^3) * (envelope (profile P) δ + 1) := by
  have hf := hs.envelope_pos hδ
  filter_upwards [lattice_box hu hv hl hD hc hd hs hδ, hu.eventually (cube_card_upper hδ)]
    with n hn hcard x i
  let U := (cube (u n) x r).filter (fun j => dist (point (u n) i) (point (u n) j) ≤ δ)
  have hU (j : Site) (hj : j ∈ U) : dist (point (u n) i) (point (u n) j) ≤ δ :=
    (Finset.mem_filter.mp hj).2
  have hunit := (pow_pos (unit_pos (u n)) 3).le
  have he := mul_le_mul_of_nonneg_left (sum_link (Active.band (b n)) (rowUnit (b n)) hδ.le hU) hunit
  rw [← mul_assoc] at he
  have hc' : unit (u n)^3 * U.card ≤ 27 * δ^3 := by
    refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_near_le hδ.le hU)) hunit).trans ?_
    rw [← cube_card_box (u n) x δ]
    exact hcard x
  refine avg_le_of_scaled_sum hr (by positivity) ?_
  rw [← Finset.sum_filter,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,mul_add]
  refine (add_le_add (he.trans hn) hc').trans ?_
  have hm : 2/c * envelope (profile P) δ + 27 ≤ max (2/c) 27 * (envelope (profile P) δ + 1) := by
    rw [mul_add,mul_one]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hf.le) (le_max_right _ _)
  calc
    _ = δ^3 * (2/c * envelope (profile P) δ + 27) := by ring
    _ ≤ δ^3 * (max (2/c) 27 * (envelope (profile P) δ + 1)) :=
      mul_le_mul_of_nonneg_left hm (pow_pos hδ _).le
    _ = _ := by field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
