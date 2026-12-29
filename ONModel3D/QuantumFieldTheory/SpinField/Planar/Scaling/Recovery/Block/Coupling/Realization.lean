module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Coupling.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Coupling.Join

/-! Put all lattice samples on one probability space with the limiting
field. Any fixed record of magnetic letters eventually agrees in
probability along the entire sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Coupling

open Critical Scaling Filter MeasureTheory ProbabilityTheory
open Cell (Row read)
open Strong.Mesh (field)
open scoped Topology ENNReal

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily}
    {a : ℕ → Spacing} {z : Spacing → Spacing} {μ : FieldLaw 2} {b : ℕ → Cut}

abbrev Space := Field 2 × (ℕ → Ω)

def sample (n : ℕ) (p : Space) : Ω := p.2 n

theorem measurable_sample (n : ℕ) : Measurable (sample n) :=
  (measurable_pi_apply n).comp measurable_snd

theorem read_le {j k : ℕ} {ω η : Field 2} (h : j ≤ k)
    (he : read b k ω = read b k η) : read b j ω = read b j η :=
  funext fun i => congrFun he (Fin.castLE h i)

theorem loss (j : ℕ) : 1 - ENNReal.ofReal (fraction j) =
    ENNReal.ofReal (1 / ((j:ℝ)+1)) := by
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (fraction_nonneg j),
    fraction,sub_sub_cancel]

theorem realization (hS : IsRawField S)
    (h : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ)) (hb : Generates Set.univ μ b) :
    ∃ ρ : Measure Space, IsProbabilityMeasure ρ ∧ ρ.map Prod.fst = μ.toMeasure ∧
      (∀ n, ρ.map (sample n) = ν.toMeasure) ∧
      ∀ j : ℕ, Tendsto (fun n => ρ.real {p | read b j p.1 ≠
        read b j (field S z (a n) (sample n p))}) atTop (𝓝 0) := by
  obtain ⟨k,hk,κ,hκ,hν,hm⟩ := schedule hS h hb
  obtain ⟨ρ,hρ,hG,hp⟩ := join μ κ
  change ∀ n, ρ.map (fun p => (p.1,sample n p)) = μ.toMeasure ⊗ₘ κ n at hp
  have hf (n) : Measurable (field S z (a n)) := (lattice_scaled hS z _).1
  refine ⟨ρ,hρ,hG,fun n => ?_,fun j => ?_⟩
  · have he := hν n
    rw [← hp,Measure.snd_map_prodMk measurable_fst (measurable_sample n)] at he
    exact he
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
    ?_ (tendsto_one_div_add_atTop_nhds_zero_nat.comp hk)
  filter_upwards [hk.eventually_ge_atTop j] with n hn
  let E : Set (Field 2 × Ω) :=
    {p | read b (k n) p.1 ≠ read b (k n) (field S z (a n) p.2)}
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Coupling
end
