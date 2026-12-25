module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Input
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Power
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor.Result

/-! All late radii are qualified with every exponent above one when the ordinary
field is asymptotically Gaussian with the Newton kernel along all radii,
plateau/drift.md. Wide records exist arbitrarily late, the second charge loses at
most `c / M` from a record to its multiple by `M`, and the constant is that of the
records with constant one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {ρ C₀ : ℝ}

/-- The growth of the second charge from qualified radii, uniformly in the radius. -/
theorem lower_uniform (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (hρ : 0 ≤ ρ) (hρ' : ρ < 3) (C₀ : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ M : ℕ, 1 ≤ M → ∃ R₀ : ℕ, ∀ R ≥ R₀, IsRecord (double i j ν) ρ C₀ R →
      c / M * double i j ν R ≤ double i j ν (M * R) := by
  obtain ⟨c,hc,hl⟩ := Tensor.double_lower h hij (Growth.tensor_separated h hij hρ C₀)
    (Growth.tensor_average h hij hρ hρ' C₀) hρ
  refine ⟨c,hc,fun M hM => ?_⟩
  by_contra! hn
  choose R hR hr hlt using hn
  have ht : Tendsto R atTop atTop := tendsto_atTop_mono hR tendsto_id
  have hF : Tensor.IsFlat i j ν ρ C₀ R := ⟨ht,hr,
    fun a b ε ha hε => ht.eventually (hf.newton a b ε ha hε),
    fun L ε hε => ht.eventually (hf.wick L ε hε)⟩
  obtain ⟨n,hn⟩ := (hl R hF M hM).exists
  exact absurd hn (not_le.mpr (hlt n))

/-- All late radii are qualified with the exponent `5 / 2`. -/
theorem record_wide (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hf : IsFree i j ν) : ∃ (C : ℝ) (R₀ : ℕ), ∀ R ≥ R₀, IsRecord (double i j ν) (5/2) C R := by
  obtain ⟨c,hc,hl⟩ := lower_uniform h hij hf (by norm_num : (0:ℝ) ≤ 5/2) (by norm_num)
    ((2:ℝ) ^ (5/2:ℝ))
  obtain ⟨k,hk⟩ : ∃ k : ℕ, 1 < c * 2 ^ k := by
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1 / c) (one_lt_two (α := ℝ))
    exact ⟨k,by rwa [div_lt_iff₀' hc] at hk⟩
  obtain ⟨R₀,hR₀⟩ := hl (2 ^ k) Nat.one_le_two_pow
  obtain ⟨m₀,hm₀,hr₀⟩ := Current.exists_record hN h hij (by norm_num : (2:ℝ) < 5/2) R₀
  have hb := Current.double_pos hN h hij
  have ha := Current.double_antitone h hij
  have hw (m : ℕ) (hm : Current.Record (double i j ν) (5/2) m) :=
    Current.record_wide h hij (by norm_num : (2:ℝ) < 5/2) hm
  have hs (m : ℕ) (hm : m₀ ≤ m) (hr : Current.Record (double i j ν) (5/2) m) :
      c / 2 ^ k * double i j ν (2 ^ m) ≤ double i j ν (2 ^ (m + k)) := by
    have h1 := hR₀ (2 ^ m) (hm₀.trans (hm.trans Nat.lt_two_pow_self.le)) (hw m hr)
    rw [← pow_add,add_comm k] at h1
    exact_mod_cast h1
  have hstep (m : ℕ) (hm : m ≥ m₀) (hr : Current.Record (double i j ν) (5/2) m) :
      (2:ℝ) ^ (5/2 * (m:ℝ)) * double i j ν (2 ^ m) <
        2 ^ (5/2 * ((m + k : ℕ):ℝ)) * double i j ν (2 ^ (m + k)) := by
    have h1 := hs m hm hr
    have h2 : (2:ℝ) ^ (5/2 * ((m + k : ℕ):ℝ)) =
        2 ^ (5/2 * (m:ℝ)) * (2 ^ (k:ℕ) * 2 ^ (3/2 * (k:ℝ))) := by
      rw [← Real.rpow_natCast,← Real.rpow_add two_pos,← Real.rpow_add two_pos]
      congr 1
      push_cast
      ring
    have h3 : (2:ℝ) ^ k ≤ 2 ^ (3/2 * (k:ℝ)) := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hp : (0:ℝ) < 2 ^ k := by positivity
    rw [h2]
    calc (2:ℝ) ^ (5/2 * (m:ℝ)) * double i j ν (2 ^ m)
        < 2 ^ (5/2 * (m:ℝ)) * ((c * 2 ^ k) * double i j ν (2 ^ m)) := by
          gcongr
          exact lt_mul_of_one_lt_left (hb _) hk
      _ = 2 ^ (5/2 * (m:ℝ)) * (2 ^ k * 2 ^ k) * (c / 2 ^ k * double i j ν (2 ^ m)) := by
          field_simp
      _ ≤ 2 ^ (5/2 * (m:ℝ)) * (2 ^ k * 2 ^ (3/2 * (k:ℝ))) * double i j ν (2 ^ (m + k)) := by
          gcongr
          exact mul_nonneg (by positivity) (hb _).le
  exact ⟨_,_,record_of_late hb ha (by norm_num) (by positivity : 0 < c / 2 ^ k)
    (fun m _ hr => hw m hr) (fun m hm hr => hs m hm hr)
    (fun n hn => exists_late hr₀ (fun m hm hr => hstep m hm hr) hn)⟩

theorem regular (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hf : IsFree i j ν) : Regular i j ν := by
  intro ρ hρ
  obtain ⟨C,R₀,hr⟩ := record_wide hN h hij hf
  obtain ⟨c,hc,hl⟩ := lower_uniform h hij hf (by norm_num : (0:ℝ) ≤ 5/2) (by norm_num) C
  have hb := Current.double_pos hN h hij
  obtain ⟨M,hM,hcM⟩ : ∃ M : ℕ, 2 ≤ M ∧ 1 ≤ c * (M:ℝ) ^ (ρ - 1) := by
    have ht := (tendsto_rpow_atTop (sub_pos.mpr hρ)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    obtain ⟨M,h1,h2⟩ := ((ht.eventually_ge_atTop (1 / c)).and (eventually_ge_atTop 2)).exists
    exact ⟨M,h2,by rwa [Function.comp_apply,div_le_iff₀' hc] at h1⟩
  have hM0 : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  obtain ⟨R₁,h1⟩ := hl M (by omega)
  refine ⟨_,_,record_of_step hb (Current.double_antitone h hij) (by linarith : 0 ≤ ρ) hM
    (R₁ := max R₀ R₁) fun R hR => ?_⟩
  have h2 := h1 R ((le_max_right _ _).trans hR) (hr R ((le_max_left _ _).trans hR))
  calc double i j ν R ≤ c * (M:ℝ) ^ (ρ - 1) * double i j ν R := le_mul_of_one_le_left (hb R).le hcM
    _ = (M:ℝ) ^ ρ * (c / M * double i j ν R) := by
        rw [Real.rpow_sub_one hM0.ne']
        ring
    _ ≤ _ := by gcongr

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
