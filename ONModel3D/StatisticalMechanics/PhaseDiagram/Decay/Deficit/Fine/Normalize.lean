module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.External
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Appell
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Amplitude

/-! Scaling the ordinary slots of the augmented cumulant, with the external
observable kept in its own units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine

open Finset MeasureTheory Cumulant

variable {Ω ι : Type} [MeasurableSpace Ω] [DecidableEq ι] [Fintype ι]

theorem block_card (ι : Type) [DecidableEq ι] [Fintype ι] : #(block ι) = Fintype.card ι + 1 := by
  rw [block,card_insert_of_notMem (by simp),card_map,card_univ]

theorem full_family (h : 1 ≤ Fintype.card ι) : Family {block ι} :=
  ⟨by simp,fun C hc => by rw [mem_singleton.mp hc,block_card]; omega⟩

theorem full_contains (i : ι) : some i ∈ block ι := by
  exact mem_insert_of_mem (mem_map.mpr ⟨i,mem_univ i,rfl⟩)

theorem cum_factor (μ : Measure Ω) (c : ℝ) (Z : Ω → ℝ) (Q : ι → Ω → ℝ) :
    cum μ (family (fun ω => c * Z ω) Q) (block ι) =
      c * cum μ (family Z Q) (block ι) := by
  let G := family Z Q
  have h (F : Ω → ℝ) : Function.update G none F = family F Q := by
    funext a
    cases a <;> simp [family,G]
  have hn : none ∈ block ι := mem_insert_self _ _
  rw [← h,← h Z,cum_slot _ hn,cum_slot _ hn,mul_sum]
  refine sum_congr rfl fun A _ => ?_
  simp only [mul_assoc, integral_const_mul]

theorem cum_scaled (μ : Measure Ω) {c : ℝ} (hc : 0 < c) (Z : Ω → ℝ) (Q : ι → Ω → ℝ) :
    cum μ (family Z (fun k ω => Q k ω / c)) (block ι) =
      cum μ (family Z Q) (block ι) / c ^ Fintype.card ι := by
  let F := family (fun ω => c * Z ω) Q
  have he : family Z (fun k ω => Q k ω / c) = fun k ω => F k ω / c := by
    funext k ω
    cases k
    · exact (mul_div_cancel_left₀ _ hc.ne').symm
    rfl
  have h := Count.cumulant_scale μ c F (block ι)
  rw [he]
  refine (show cum μ (fun k ω => F k ω / c) (block ι) =
    cum μ F (block ι) / c ^ #(block ι) from h).trans ?_
  rw [block_card,pow_succ']
  unfold F
  rw [cum_factor]
  field_simp

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {R r : ℕ}

theorem tame_continuous {f : SpinConfiguration N → ℝ} (hf : Continuous f) : Tame f := by
  obtain ⟨C,hC⟩ := isCompact_range hf |>.isBounded.exists_norm_le
  exact ⟨hf.measurable,C,fun σ => hC _ (Set.mem_range_self σ)⟩

theorem mean_table {Z : SpinConfiguration N → ℝ} (hZ : Tame Z)
    (hu : 0 < unit i j ν R) (x : Fin r → Site) :
    (∫ σ, Z σ * appellAt i j ν R x σ ∂ν.toMeasure) =
      sample i j ν Z {block (Fin r)} x / √(unit i j ν R)^r := by
  have h := cum_scaled ν.toMeasure (Real.sqrt_pos.mpr hu) Z (fun k => amp i j (x k))
  rw [Fintype.card_fin] at h
  rw [sample,prod_singleton,appellAt,expectation_appell x hZ (fun i' =>
    tame_continuous (Mirror.signal_continuous i j ν R (x i')))]
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine
end
