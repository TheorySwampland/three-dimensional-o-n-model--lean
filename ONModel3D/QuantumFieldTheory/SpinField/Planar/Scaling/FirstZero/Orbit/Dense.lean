module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Return
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Spread
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Return.Selection

/-! Select one two-sided return for all charges and positive rational
radii. The same radial modulus holds at the selected point and every
iterate, so the return extends to every separated pair of centers. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit

open Critical.Interaction Collision Filter QFTInfra.Foundation
open Collision.Pole (tip tip_ne_zero)
open Return (Tail shift)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {Δ : ℝ} {F : Tail → FieldLaw 2}

theorem extend_return_on (h : ∀ U, Snapshot ν S z (F U) U)
    {U : Tail} {L : Filter ℕ} {v : ℕ → Tail}
    (ha : ∀ (k : ℕ) (r : ℚ), 0 < r →
      Tendsto (fun n => reading (F (v n)) k 0 ((r:ℝ) • tip)) L
        (𝓝 (reading (F U) k 0 ((r:ℝ) • tip))))
    (k : ℕ) (x y : Point 2) (hxy : x ≠ y) :
    Tendsto (fun n => reading (F (v n)) k x y) L (𝓝 (reading (F U) k x y)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have he' : 0 < ε/3 := by positivity
  obtain ⟨δ,hδ,hd⟩ := reading_radial_on (h U).toSeparatedBound k hxy he'
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (lt_add_of_pos_right (radius (x-y)) hδ)
  have hp : 0 < (r : ℝ) := (radius_pos (sub_ne_zero.mpr hxy)).trans hr
  have hc : dist (r:ℝ) (radius (x-y)) < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr)]
    linarith only [hr']
  filter_upwards [Metric.tendsto_nhds.mp (ha k r (by exact_mod_cast hp)) _ he'] with n hn
  have hx := hd (h (v n)) hc
  rw [dist_comm] at hx
  exact (dist_triangle4 _ _ _ _).trans_lt
    ((add_lt_add (add_lt_add hx hn) (hd (h U) hc)).trans_eq (by ring))

/-- A countable set of measurable axial readings detects convergence
of every separated pair along any given sequence of tails. -/
theorem reading_basis_on (h : ∀ U, Snapshot ν S z (F U) U) :
    ∃ B : ℕ → Tail → ℝ, (∀ k, @Measurable Tail ℝ (borel Tail) _ (B k)) ∧
      ∀ {U : Tail} {L : Filter ℕ} {v : ℕ → Tail},
        (∀ j, Tendsto (fun n => B j (v n)) L (𝓝 (B j U))) →
        ∀ (k : ℕ) (x y : Point 2), x ≠ y →
          Tendsto (fun n => reading (F (v n)) k x y) L (𝓝 (reading (F U) k x y)) := by
  have : Nonempty {r : ℚ // 0 < r} := ⟨1,one_pos⟩
  obtain ⟨e,he⟩ := exists_surjective_nat (ℕ × {r : ℚ // 0 < r})
  let B (j : ℕ) (U : Tail) := reading (F U) (e j).1 0 (((e j).2.val : ℝ) • tip)
  have hb (j : ℕ) : @Measurable Tail ℝ (borel Tail) _ (B j) := by
    have hp : 0 < ((e j).2.val : ℝ) := by exact_mod_cast (e j).2.property
    exact measurable_reading_on h (e j).1 fun U =>
      (h U).repeat_reading _ (smul_ne_zero hp.ne' tip_ne_zero).symm
  refine ⟨B,hb,?_⟩
  intro U L v hv
  refine extend_return_on h ?_
  intro k r hr
  obtain ⟨j,hj⟩ := he (k,⟨r,hr⟩)
  simpa only [B,hj] using! hv j

theorem dense_return_on (h : ∀ U, Snapshot ν S z (F U) U) :
    ∃ q : Cycle, Tendsto q.down (q.inward.val : Filter ℕ) (𝓝 q.main) ∧
      Tendsto q.up (q.outward.val : Filter ℕ) (𝓝 q.main) ∧
      (∀ (k : ℕ) (x y : Point 2), x ≠ y →
        Tendsto (fun n => reading (F (q.down n)) k x y) (q.inward.val : Filter ℕ)
          (𝓝 (reading (F q.main) k x y))) ∧
      (∀ (k : ℕ) (x y : Point 2), x ≠ y →
        Tendsto (fun n => reading (F (q.up n)) k x y) (q.outward.val : Filter ℕ)
          (𝓝 (reading (F q.main) k x y))) := by
  obtain ⟨B,hb,hread⟩ := reading_basis_on h
  obtain ⟨U,V,W,hV,hW,hu,hd,hru,hrd⟩ := Return.selection shift B hb
  let q : Cycle := ⟨U,⟨W,hW⟩,⟨V,hV⟩⟩
  exact ⟨q,hd,hu,hread (v := q.down) hrd,hread (v := q.up) hru⟩

theorem dense_return (h : ∀ U, Sample ν S z (F U) Δ U) :
    ∃ q : Cycle, Tendsto q.down (q.inward.val : Filter ℕ) (𝓝 q.main) ∧
      Tendsto q.up (q.outward.val : Filter ℕ) (𝓝 q.main) ∧
      (∀ (k : ℕ) (x y : Point 2), x ≠ y →
        Tendsto (fun n => reading (F (q.down n)) k x y) (q.inward.val : Filter ℕ)
          (𝓝 (reading (F q.main) k x y))) ∧
      (∀ (k : ℕ) (x y : Point 2), x ≠ y →
        Tendsto (fun n => reading (F (q.up n)) k x y) (q.outward.val : Filter ℕ)
          (𝓝 (reading (F q.main) k x y))) :=
  dense_return_on fun U => (h U).snapshot

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit
