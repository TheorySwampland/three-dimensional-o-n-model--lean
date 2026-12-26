module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal.Zero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Taylor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal.Tail

/-! Use the small-dose estimate for both signs at a fixed remote
distance, with transfer accuracy smaller than the square of the dose.
The unmarked signal tends to zero in the iterated limit, so the
mixed response vanishes. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal

open Filter
open Cloud (Stage cluster)
open Collision.Ring (factor)
open Collision.Projection (Proper Reading lead)
open Collision.Probe (read)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Δ : ℝ} {b : ℕ → ℝ} {k : ℕ} {s : ℝ}

theorem unmarked (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hb : CollisionLaw μ Δ b) (hd : Terminal.Degree b (k+2))
    (hs : s ≠ 0) :
    Tendsto (fun p => endpoint ν z Δ k s p.1 p.2 [] []) limit (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  rw [limit,eventually_curry_iff]
  filter_upwards [eventually_ge_atTop (10:ℝ),
    Metric.tendsto_nhds.mp (empty_zero h hg hb hd hs) _ (half_pos hε)] with R hr he
  filter_upwards [Metric.tendsto_nhds.mp (empty_limit h hg hu hb hr k s)
    _ (half_pos hε)] with a ha
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add ha he).trans_eq (add_halves _))

private theorem price {W : Peak.Windows} {n : ℕ} {F H I : Reading} {K t C u ε : ℝ}
    (ht : Probe.Taylor W n H I t (C*t^2))
    (hp : |read W n F| ≤ (K+(4*u)⁻¹)*F [] [] + u*ε)
    (hf : |F [] [] - H [] []| ≤ t^2) (hg : |read W n F - read W n H| ≤ t^2) :
    |F [] [] - I [] [] - t * Probe.apply W n I [] []| ≤ (C+1)*t^2 ∧
    |read W n I + t * read W n (Probe.apply W n I)| ≤
      (C+1)*t^2 + (K+(4*u)⁻¹)*F [] [] + u*ε := by
  obtain ⟨h₁,h₂⟩ := ht
  rw [abs_le] at h₁ h₂ hp hf hg
  constructor <;> rw [abs_le] <;> constructor <;> linarith only [h₁,h₂,hp,hf,hg]

theorem decay (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hb : CollisionLaw μ Δ b) (hd : Terminal.Degree b (k+2))
    (hs : Proper k s) (W : Peak.Windows) :
    Tendsto (fun p => read W p.2.2 (Probe.apply W p.2.2 (endpoint ν z Δ k s p.1 p.2)))
      limit (𝓝 0) := by
  let A := max 256 (factor Δ W.r)
  have ha : 256 ≤ A := le_max_left ..
  obtain ⟨M,hM⟩ := Ring.exists_capacity h.toRegular A (by linarith only [ha])
  obtain ⟨Q,hQ,hQ',h₁⟩ := Evolution.budget h.toRegular hg ha hM zero_le_one
  have hc : factor Δ W.r ≤ Q.C := hQ.symm ▸ (le_max_right ..)
  let L := max 1 (max (Evolution.size (lead s)) (Evolution.size (Projection.tail s)))
  have hl : 0 < L := zero_lt_one.trans_le (le_max_left ..)
  obtain ⟨C,hC,ht⟩ := Probe.taylor (Q := Q) W k hc h₁.ge hl
  let data := fun p : ℝ × Stage => endpoint ν z Δ k s p.1 p.2
  refine Terminal.tail (z₁ := fun p => Probe.apply W p.2.2 (data p) [] [])
    (r₀ := fun p => read W p.2.2 (data p))
    (unmarked h hg hu hb hd hs.1.ne') (by positivity : 0 < C+1)
    (div_pos (by norm_num : (0:ℝ) < 1/16) Q.capacity.1) ?_
  intro ε hε
  obtain ⟨K,hK,hp⟩ := Probe.response h hu hb hd hs hc h₁.ge hε
  refine ⟨K,hK,?_⟩
  intro t h₀ hsmall u hu'
  have hm := (le_div_iff₀' Q.capacity.1).mp hsmall
  have hsq : 0 < t^2 := sq_pos_of_ne_zero (abs_pos.mp h₀)
  rw [limit,eventually_curry_iff]
  filter_upwards [eventually_ge_atTop (10:ℝ)] with R hr
  filter_upwards [hp hr hm u hu' (t^2) hsq,ht hr hm] with a ha hh
  obtain ⟨F,hF,hf,hg',hi⟩ := ha
  have ht' := hh (lead s) (Projection.tail s)
    ((le_max_left ..).trans (le_max_right ..)) ((le_max_right ..).trans (le_max_right ..))
  exact ⟨F [] [],hF,price ht' hf hg' hi⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal
