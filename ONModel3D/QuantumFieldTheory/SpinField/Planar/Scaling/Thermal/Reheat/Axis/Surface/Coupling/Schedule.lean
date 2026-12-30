module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Coupling.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Coupling.Realization

/-! Match increasingly long records to the magnetic field on one probability space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matching

open Critical Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Recovery Recovery.Block Recovery.Block.Coupling
open Recovery.Cell (Row atom read)
open Recovery.Strong.Mesh (field)
open Recovery.Limit (weight_nonneg continuous_weight locally_constant off_zero)
open scoped Topology ENNReal

local notation "Ω" => SpinConfiguration 2

variable {ν : ℕ → ProbabilityMeasure Ω} {S : LatticeFamily}
    {a z : ℕ → Spacing} {μ : FieldLaw 2} {b : ℕ → Cut}

theorem lengths (hS : IsRawField S)
    (h : Tendsto (fun i => law (ν i) S (fun _ => z i) (a i)) atTop (𝓝 μ)) (hb : Generates Set.univ μ b) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ ∀ n, ∀ r : Row (k n),
      fraction (k n) * μ.toMeasure.real {ω | read b (k n) ω = r} ≤
        (ν n).toMeasure.real (atom b (k n) (field S (fun _ => z n) (a n)) r) := by
  classical
  let P (n j : ℕ) := ∀ r : Row j, fraction j * μ.toMeasure.real {ω | read b j ω = r} ≤
    (ν n).toMeasure.real (atom b j (field S (fun _ => z n) (a n)) r)
  have h₀ (n) : P n 0 := by
    intro r
    simp [fraction]
  have h₁ (j : ℕ) : ∀ᶠ n in atTop, P n j := by
    refine eventually_all.mpr fun r => ?_
    have hv := probability hS h hb r
    by_cases hz : μ.toMeasure.real {ω | read b j ω = r} = 0
    · exact .of_forall fun _ => by rw [hz,mul_zero]; exact measureReal_nonneg
    have hl : fraction j < 1 := sub_lt_self _ (by positivity)
    exact hv.eventually_const_le ((mul_lt_mul_of_pos_right hl
      (lt_of_le_of_ne measureReal_nonneg (Ne.symm hz))).trans_eq (one_mul _))
  let k n := Nat.findGreatest (P n) n
  refine ⟨k,tendsto_atTop.mpr fun j => ?_,
    fun n => Nat.findGreatest_spec (P := P n) (Nat.zero_le n) (h₀ n)⟩
  filter_upwards [eventually_ge_atTop j,h₁ j] with n hn hi
  exact Nat.le_findGreatest (P := P n) hn hi

theorem schedule (hS : IsRawField S)
    (h : Tendsto (fun i => law (ν i) S (fun _ => z i) (a i)) atTop (𝓝 μ)) (hb : Generates Set.univ μ b) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ ∃ κ : ℕ → Kernel (Field 2) Ω,
      (∀ n, IsMarkovKernel (κ n)) ∧ (∀ n, (μ.toMeasure ⊗ₘ κ n).snd = (ν n).toMeasure) ∧
      ∀ n, (μ.toMeasure ⊗ₘ κ n) {p | read b (k n) p.1 ≠
        read b (k n) (field S (fun _ => z n) (a n) p.2)} ≤ 1 - ENNReal.ofReal (fraction (k n)) := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure (ν 0).toMeasure
  obtain ⟨k,hk,ht⟩ := lengths hS h hb
  have hm (n) : Measurable (field S (fun _ => z n) (a n)) := (lattice_scaled hS (fun _ => z n) _).1
  choose κ hc hν hq using fun n =>
    couple (μ := μ.toMeasure) (ν := (ν n).toMeasure) (Cell.measurable_read b (k n))
      ((Cell.measurable_read b (k n)).comp (hm n)) (fraction_nonneg _) (ht n)
  exact ⟨k,hk,κ,hc,hν,hq⟩

theorem realization (hS : IsRawField S)
    (h : Tendsto (fun i => law (ν i) S (fun _ => z i) (a i)) atTop (𝓝 μ)) (hb : Generates Set.univ μ b) :
    ∃ ρ : Measure Space, IsProbabilityMeasure ρ ∧ ρ.map Prod.fst = μ.toMeasure ∧
      (∀ n, ρ.map (sample n) = (ν n).toMeasure) ∧
      ∀ j : ℕ, Tendsto (fun n => ρ.real {p | read b j p.1 ≠
        read b j (field S (fun _ => z n) (a n) (sample n p))}) atTop (𝓝 0) := by
  obtain ⟨k,hk,κ,hκ,hν,hm⟩ := schedule hS h hb
  obtain ⟨ρ,hρ,hG,hp⟩ := join μ κ
  change ∀ n, ρ.map (fun p => (p.1,sample n p)) = μ.toMeasure ⊗ₘ κ n at hp
  have hf (n) : Measurable (field S (fun _ => z n) (a n)) := (lattice_scaled hS (fun _ => z n) _).1
  refine ⟨ρ,hρ,hG,fun n => ?_,fun j => ?_⟩
  · have he := hν n
    rw [← hp,Measure.snd_map_prodMk measurable_fst (measurable_sample n)] at he
    exact he
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
    ?_ (tendsto_one_div_add_atTop_nhds_zero_nat.comp hk)
  filter_upwards [hk.eventually_ge_atTop j] with n hn
  let E : Set (Field 2 × Ω) :=
    {p | read b (k n) p.1 ≠ read b (k n) (field S (fun _ => z n) (a n) p.2)}
  have he : MeasurableSet E := (measurableSet_eq_fun
    ((Cell.measurable_read _ _).comp measurable_fst)
    ((Cell.measurable_read _ _).comp ((hf _).comp measurable_snd))).compl
  have hq : (μ.toMeasure ⊗ₘ κ n) E ≤ 1 - ENNReal.ofReal (fraction (k n)) := hm n
  rw [← hp n,Measure.map_apply (measurable_fst.prodMk (measurable_sample n)) he,loss] at hq
  have hm' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hq
  rw [ENNReal.toReal_ofReal (by positivity)] at hm'
  refine le_trans (measureReal_mono ?_) hm'
  intro p hx heq
  exact hx (read_le hn heq)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matching
end
