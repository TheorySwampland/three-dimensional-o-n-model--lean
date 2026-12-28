module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer.Space

/-! The lower estimate uses only the field limit. Each bounded exterior
probe is fixed before removing the lattice ball. Exact orthogonality
then compares the two projection norms on the same sample. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier

open Critical Critical.Interaction Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open scoped Topology InnerProductSpace

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {hS : IsRawField S} {u : ℕ → ℕ} {hu : ∀ i, 0 < u i} {a r ε : ℝ}
    {Y : Test} {v : Magnetic Q} {G : ℕ → Observable}

theorem fixed (ν : State) (hS : IsRawField S) (f : RealTest) {n : ℕ} (hn : 0 < n)
    (hY : Outside (a/4) Y) (σ : SpinConfiguration 2) (η : Pattern 2 (ball (width a n))) :
    sample ν hS f (reciprocal n hn) Y (fillRegion (ball (width a n)) σ η) =
      sample ν hS f (reciprocal n hn) Y σ := by
  apply hY
  intro g hg
  have hs := ((lattice_scaled hS (probeUnit ν S f)) (reciprocal n hn)).2
  refine ((hs (fillRegion (ball (width a n)) σ η) g).congr_fun ?_).unique (hs σ g)
  intro x
  by_cases hx : x ∈ ball (width a n)
  · have hh : radius (fun j => (reciprocal n hn).val * (x j : ℝ)) ≤ a/4 := by
      rw [radius_sample, div_le_iff₀ (Nat.cast_pos.mpr hn)]
      exact (mem_ball.mp hx).le.trans_eq (by unfold width; ring)
    rw [hg _ hh,inner_zero_left,inner_zero_left]
  simp only [fillRegion,dite_eq_right hx]

theorem orthogonal (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (f : RealTest)
    {n : ℕ} (hn : 0 < n) (hY : Outside (a/4) Y) (F : Observable) :
    ⟪predicted ν (width a n) F, read ν hS f (reciprocal n hn) Y⟫_ℝ =
      ⟪vector ν F, read ν hS f (reciprocal n hn) Y⟫_ℝ := by
  rw [real_inner_comm, predicted, vector, read, ContinuousMap.inner_toLp, real_inner_comm,
    vector, ContinuousMap.inner_toLp]
  simp only [starRingEnd_apply, star_trivial, ContinuousMap.coe_mk]
  exact (exterior_pair hν _ F _ (fixed ν hS f hn hY)).symm

theorem approximate (v : Magnetic Q) (r : ℝ) (he : 0 < ε) :
    ∃ Y : Test, Outside r Y ∧ ‖Outer.predict r v - probe Q Y‖ < ε := by
  have hm : Outer.predict r v ∈ closure (Outer.raw Q r : Set (Magnetic Q)) :=
    Outer.predict_mem r v
  obtain ⟨w, ⟨Y,hY,rfl⟩, hw⟩ := Metric.mem_closure_iff.mp hm ε he
  exact ⟨Y,hY,by rwa [← dist_eq_norm]⟩

theorem score_limit (hν : IsFreeBoundaryState betaChi ν)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hu i))) atTop (𝓝 Q))
    (hs : Strong hS f hu (fun i => vector ν (G i)) v) (hY : Outside (a/4) Y) :
    Tendsto (fun i =>
      let Z := read ν hS f (reciprocal (u i) (hu i)) Y
      2 * ⟪predicted ν (width a (u i)) (G i), Z⟫_ℝ - ‖Z‖^2)
      atTop (𝓝 (‖Outer.predict (a/4) v‖^2 - ‖Outer.predict (a/4) v - probe Q Y‖^2)) := by
  have hy := strong_read hS f hu ν Q Y
  have ht := ((hs.inner hl hy).const_mul 2).sub ((hy.norm hl).pow 2)
  have he : 2 * ⟪v,probe Q Y⟫_ℝ - ‖probe Q Y‖^2 =
      ‖Outer.predict (a/4) v‖^2 - ‖Outer.predict (a/4) v - probe Q Y‖^2 := by
    rw [norm_sub_sq_real, Outer.inner (Outer.mem hY)]
    ring
  rw [he] at ht
  refine ht.congr fun i => ?_
  dsimp only
  rw [orthogonal hν hS f (hu i) hY]

theorem lower (hν : IsFreeBoundaryState betaChi ν)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hu i))) atTop (𝓝 Q))
    (hs : Strong hS f hu (fun i => vector ν (G i)) v) (a : ℝ) (he : 0 < ε) :
    ∀ᶠ i in atTop, ‖Outer.predict (a/4) v‖^2 - ε <
      copyPair ν (width a (u i)) (G i) (G i) := by
  obtain ⟨Y,hY,hy⟩ := approximate v (a/4) (Real.sqrt_pos.mpr he)
  have he' := (Real.lt_sqrt (norm_nonneg _)).mp hy
  filter_upwards [(score_limit hν hl hs hY).eventually_const_lt
    (sub_lt_sub_left he' (‖Outer.predict (a/4) v‖^2))] with i hi
  refine hi.trans_le ?_
  rw [← inner_predicted hν, real_inner_self_eq_norm_sq]
  dsimp only
  have h := sq_nonneg ‖predicted ν (width a (u i)) (G i) -
    read ν hS f (reciprocal (u i) (hu i)) Y‖
  rw [norm_sub_sq_real] at h
  linarith only [h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier
end
