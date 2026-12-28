module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Insertion.Clip

/-! The true magnetic pair has a strong second-order limit on a
realizing sequence. The square of the pair uses exactly the two
orientations in the fourth moment formula. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Filter MeasureTheory
open NonGaussian.Pairing (integrableWords_of_limit)
open scoped InnerProductSpace Topology

variable (ν : State) {S : LatticeFamily} (hS : IsRawField S) (f : RealTest)
    {Q : FieldLaw 2} {u : ℕ → ℕ} {hup : ∀ i, 0 < u i} (H : Infrared.Dipole)

def pair (δ : Spacing) : Vector ν :=
  ContinuousMap.toLp 2 ν.toMeasure ℝ (Infrared.sample hS (probeUnit ν S f) δ H)

theorem pair_sq (δ : Spacing) :
    ‖pair ν hS f H δ‖ ^ 2 =
      ∫ ω, H.read ω * H.read ω ∂(law ν S (probeUnit ν S f) δ).toMeasure := by
  erw [← real_inner_self_eq_norm_sq, pair, ContinuousMap.inner_toLp, law,
    ProbabilityMeasure.toMeasure_map, integral_map
      ((lattice_scaled hS (probeUnit ν S f)) δ).1.aemeasurable
      (H.continuous_read.mul H.continuous_read).aestronglyMeasurable]
  simp only [starRingEnd_apply, star_trivial]
  rfl

theorem pair_error (δ : Spacing) (n : ℕ) :
    ‖pair ν hS f H δ - read ν hS f δ (clip H n)‖ ^ 2 ≤
      ‖pair ν hS f H δ‖ ^ 2 - ‖read ν hS f δ (clip H n)‖ ^ 2 := by
  have hh : 0 ≤ ⟪pair ν hS f H δ - read ν hS f δ (clip H n),
      read ν hS f δ (clip H n)⟫_ℝ := by
    rw [pair, read, ← map_sub, ContinuousMap.inner_toLp]
    simp only [starRingEnd_apply, star_trivial, ContinuousMap.sub_apply]
    exact integral_nonneg fun σ => clip_pair H n ((probeUnit ν S f δ).val • S δ σ)
  rw [inner_sub_left, real_inner_self_eq_norm_sq] at hh
  rw [norm_sub_sq_real]
  linarith only [hh]

variable {ν f}
    (hc : HasFieldLimit atTop
      (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i))) Q)

theorem tendsto_pair_sq :
    Tendsto (fun i => ‖pair ν hS f H (reciprocal (u i) (hup i))‖ ^ 2)
      atTop (𝓝 (‖dipole H (integrableWords_of_limit hc)‖ ^ 2)) := by
  let X := fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i))
  have hi (i) : Collision.HasProducts (X i) := integrable_law ν hS _ _
  have he (i) := (H.product (hi i) H).2
  have ht (p q : List RealTest) :=
    (Complex.continuous_re.tendsto _).comp (Collision.tendsto_moment hc p q)
  change HasFieldLimit atTop X Q at hc
  simp only [pair_sq, dipole_sq]
  simp only [sq, (H.product (integrableWords_of_limit hc) H).2]
  refine (((ht [H.1,H.1] [H.2,H.2]).add (ht [H.1,H.2] [H.2,H.1])).div_const 2).congr ?_
  exact fun i => (he i).symm

theorem strong_pair :
    Strong hS f hup (fun i => pair ν hS f H (reciprocal (u i) (hup i)))
      (dipole H (integrableWords_of_limit hc)) := by
  intro ε hε
  have ht := tendsto_clip_sq H (integrableWords_of_limit hc)
  have hh := (tendsto_const_nhds (x := ‖dipole H (integrableWords_of_limit hc)‖ ^ 2)).sub ht
  rw [sub_self] at hh
  obtain ⟨n,hn⟩ := (hh.eventually_lt_const (sq_pos_of_pos hε)).exists
  refine ⟨clip H n, lt_of_pow_lt_pow_left₀ 2 hε.le
    ((dipole_error H _ n).trans_lt hn), ?_⟩
  have hs := (tendsto_pair_sq hS H hc).sub (tendsto_read_sq ν hS f hc.1 (clip H n))
  filter_upwards [hs.eventually_lt_const hn] with i hi
  exact lt_of_pow_lt_pow_left₀ 2 hε.le ((pair_error ν hS f H _ n).trans_lt hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
end
