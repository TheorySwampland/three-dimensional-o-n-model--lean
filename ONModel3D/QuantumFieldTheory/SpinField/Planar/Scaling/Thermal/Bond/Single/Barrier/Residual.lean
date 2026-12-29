module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Saturation

/-! A cofinal overlap test suffices. To rule out a failure at a fixed
pulse, take an increasing sequence of failing lattice sizes and compare
the pulse with one later witness by strong convergence. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open Collision (HasProducts)
open scoped Topology InnerProductSpace

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {hS : IsRawField S} {u : ℕ → ℕ} {hu : ∀ i, 0 < u i} {Δ ε : ℝ}
    {X : ℕ → Pulse} {v : Magnetic Q} {hQ : HasProducts Q}

private theorem cofinal (hν : IsFreeBoundaryState betaChi ν)
    (hl : HasFieldLimit atTop
      (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hu i))) Q)
    (ht : Tendsto u atTop atTop) (hs : Saturated ν hS f Q X) (he : 0 < ε)
    (hw : ∀ᶠ m in atTop, Strong hS f hu (fun i => lattice ν hS f (X m) (u i) (hu i))
      (Outer.predict (1/4) ((X m).value hQ)))
    (hv : Tendsto (fun m => ‖Outer.predict (1/4) ((X m).value hQ)‖) atTop (𝓝 1))
    {k : ℕ → ℕ} (hk : StrictMono k) :
    ∃ᶠ m in atTop, ∃ᶠ j in atTop,
      Close ν (u (k j)) (lattice ν hS f (X m) (u (k j)) (hu (k j))) ε := by
  let δ := min 1 (ε^2/4)
  have hd : 0 < δ := lt_min zero_lt_one (by positivity)
  have he' : 4*δ ≤ ε^2 := (le_div_iff₀' (by norm_num : (0:ℝ) < 4)).mp (min_le_right ..)
  obtain ⟨l,hl',hm⟩ := strictMono_subseq_of_tendsto_atTop (ht.comp hk.tendsto_atTop)
  let g := k ∘ l
  have hg := (hk.comp hl').tendsto_atTop
  have hh : HasFieldLimit atTop
      (fun j => law ν S (probeUnit ν S f) (reciprocal (u (g j)) (hu (g j)))) Q :=
    ⟨hl.1.comp hg,fun n w => ⟨(hl.2 n w).1,fun _ => (hl.2 n w).2.1 _,(hl.2 n w).2.2.comp hg⟩⟩
  have hw' := hw.and (hv.eventually_lt_const (lt_add_of_pos_right _ hd))
  refine ((hs _ (fun j => hu (g j)) hm hh δ hd).and_eventually hw').mono ?_
  rintro m ⟨h,hm',hv'⟩
  have ho := ((hm'.norm hl.1).comp hg).eventually_lt_const hv'
  refine hl'.tendsto_atTop.frequently ?_
  exact (h.and_eventually ho).mono fun j hj => close_of_pair hν he (min_le_left ..)
    he' hj.2.le (by rw [← overlap_eq hν]; exact hj.1)

theorem Saturated.residual (hs : Saturated ν hS f Q X)
    (hν : IsFreeBoundaryState betaChi ν) (hf : f ≠ 0)
    (sc : Scales Q Δ) (hx : Shrinks X)
    (hv : Tendsto (fun m => Outer.predict (1/4) ((X m).value hQ)) atTop (𝓝 v))
    (hn : ‖v‖ = 1) : Residual ν hS f Q X := by
  intro u hu ht hl ε he
  have hw := sequence (hQ := hQ) hν hS hf ht hl sc hx
  have hnorm := hv.norm
  rw [hn] at hnorm
  have hclose := hw.and (Metric.tendsto_nhds.mp hv (ε/4) (by positivity))
  filter_upwards [hclose] with m hm
  change ∀ᶠ i in atTop, Close ν (u i) (lattice ν hS f (X m) (u i) (hu i)) ε
  by_contra hbad
  obtain ⟨k,hk,hk'⟩ := extraction_of_frequently_atTop (not_eventually.mp hbad)
  obtain ⟨l,hh,hc⟩ := ((cofinal hν hl ht hs (half_pos he) hw hnorm hk).and_eventually hclose).exists
  have hd : ‖Outer.predict (1/4) ((X m).value hQ) - Outer.predict (1/4) ((X l).value hQ)‖ <
      ε/2 := by
    rw [← dist_eq_norm]
    refine (dist_triangle _ v _).trans_lt ?_
    rw [dist_comm v]
    exact (add_lt_add hm.2 hc.2).trans_eq (by ring)
  have hu' := ((hm.1.sub hc.1).norm hl.1).eventually_lt_const hd
  obtain ⟨j,hj,hj'⟩ := (hh.and_eventually (hk.tendsto_atTop.eventually hu')).exists
  exact hk' j (hj.transfer hj')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier
end
