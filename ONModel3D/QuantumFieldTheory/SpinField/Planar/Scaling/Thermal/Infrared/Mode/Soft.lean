module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode.Pickup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Record

/-! Soft wall signs with positive rational parameters suffice for every
exterior record. Approximation is uniform in the wall reading and the
row multiplier, after clipping the inner observable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode

open Filter MeasureTheory
open Collision (State)
open Stress.Fixed.Construction.Trim (clip_bound)
open scoped Topology

abbrev Level := {q : ℚ // 0 < (q:ℝ)}

private theorem level_error (X : Observable) {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    (h : t < u) (σ : SpinConfiguration 2) :
    |score X ht σ - score X hu σ| ≤ (u-t)/t := by
  let x := X σ
  change |x/(|x|+t) - x/(|x|+u)| ≤ _
  have hf : x/(|x|+t) - x/(|x|+u) = x/(|x|+u) * ((u-t)/(|x|+t)) := by
    field_simp
    ring
  rw [hf, abs_mul, abs_of_pos (by positivity : 0 < (u-t)/(|x|+t))]
  exact (mul_le_of_le_one_left (by positivity) (score_bound X hu σ)).trans
    (div_le_div_of_nonneg_left (sub_nonneg.mpr h.le) ht (le_add_of_nonneg_left (abs_nonneg _)))

theorem dense {π : ℕ → State} {X Y : ℕ → Observable} {x t : ℝ}
    (h : ∀ q : Level, ∃ f : ℝ →L[ℝ] ℝ,
      Tendsto (fun i => pairing (π i) (X i) (score (Y i) q.property)) atTop (𝓝 (f x)))
    (ht : 0 < t) :
    Record π X (fun i => score (Y i) ht) x := by
  intro T hT ε hε
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_add_of_pos_right t
    (by positivity : 0 < ε*t/T))
  let u : Level := ⟨q,ht.trans hq⟩
  let F (i : ℕ) := score (Y i) u.property
  refine ⟨1,fun _ => F,fun _ _ => 1,by simp,?_,fun _ => h u,?_⟩
  · intro i σ
    simpa using score_bound (Y i) u.property σ
  have hd : T * (((q:ℝ)-t)/t) ≤ ε := by
    rw [← mul_div_assoc,div_le_iff₀ ht,mul_comm]
    exact (le_div_iff₀ hT).mp (sub_le_iff_le_add'.mpr hq'.le)
  refine Eventually.of_forall fun i => ?_
  simp only [Fintype.sum_unique,one_smul]
  rw [pairing,pairing, ← integral_sub (integrable_mul ..) (integrable_mul ..)]
  refine abs_integral_le_integral_abs.trans ?_
  have hi := (integrable_mul (π i) (clipped T (X i)) (score (Y i) ht)).sub
    (integrable_mul (π i) (clipped T (X i)) (F i))
  refine (integral_mono hi.abs (integrable_const ε) ?_).trans_eq (by simp)
  intro σ
  change |clipped T (X i) σ * score (Y i) ht σ - clipped T (X i) σ * F i σ| ≤ ε
  rw [← mul_sub, abs_mul]
  exact (mul_le_mul (clip_bound hT.le _) (level_error (Y i) ht u.property hq σ)
    (abs_nonneg _) hT.le).trans hd

theorem collect {ι : Type} [Countable ι] (v : ι → ℕ → ℝ)
    (hb : ∀ j, ∃ C : ℝ, ∀ᶠ i in atTop, |v j i| ≤ C) :
    ∃ (σ : ℕ → ℕ) (g : ι → ℝ), StrictMono σ ∧
      ∀ j, Tendsto (v j ∘ σ) atTop (𝓝 (g j)) := by
  choose C hC using hb
  let u (i : ℕ) (j : ι) := if |v j i| ≤ C j then v j i else 0
  have hu (i : ℕ) : u i ∈ Set.univ.pi (fun j => Set.Icc (-(C j)) (C j)) := by
    intro j _
    apply abs_le.mp
    unfold u
    split
    · assumption
    · obtain ⟨k,hk⟩ := (hC j).exists
      rw [abs_zero]
      exact (abs_nonneg _).trans hk
  have hc : IsCompact (Set.univ.pi (fun j => Set.Icc (-(C j)) (C j))) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨g, _, σ, hσ, hlim⟩ := hc.tendsto_subseq hu
  refine ⟨σ, g, hσ, fun j => (tendsto_pi_nhds.mp hlim j).congr' ?_⟩
  filter_upwards [hσ.tendsto_atTop.eventually (hC j)] with i hi
  exact ite_eq_left hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode
end
