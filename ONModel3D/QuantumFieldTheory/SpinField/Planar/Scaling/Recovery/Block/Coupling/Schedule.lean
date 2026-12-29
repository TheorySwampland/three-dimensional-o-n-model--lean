module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Coupling.Fill
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Limit

/-! Choose the common record length after fixing the convergent field
laws. A single schedule works at every mesh, including the initial
indices, where matching an empty record imposes no cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Coupling

open Critical Scaling Filter MeasureTheory ProbabilityTheory
open Cell (Row atom read)
open Strong.Mesh (field)
open scoped Topology ENNReal

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily}
    {a : ℕ → Spacing} {z : Spacing → Spacing} {μ : FieldLaw 2} {b : ℕ → Cut}

def fraction (j : ℕ) : ℝ := 1 - 1 / ((j:ℝ) + 1)

theorem fraction_nonneg (j : ℕ) : 0 ≤ fraction j :=
  sub_nonneg.mpr ((div_le_one (by positivity)).mpr (le_add_of_nonneg_left (by positivity)))

theorem lengths (hS : IsRawField S)
    (h : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ)) (hb : Generates Set.univ μ b) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ ∀ n, ∀ r : Row (k n),
      fraction (k n) * μ.toMeasure.real {ω | read b (k n) ω = r} ≤
        ν.toMeasure.real (atom b (k n) (field S z (a n)) r) := by
  classical
  let P (n j : ℕ) := ∀ r : Row j, fraction j * μ.toMeasure.real {ω | read b j ω = r} ≤
    ν.toMeasure.real (atom b j (field S z (a n)) r)
  have h₀ (n) : P n 0 := by
    intro r
    simp [fraction]
  have h₁ (j : ℕ) : ∀ᶠ n in atTop, P n j := by
    refine eventually_all.mpr fun r => ?_
    have hv := Limit.probability hS h hb r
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
    (h : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ)) (hb : Generates Set.univ μ b) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ ∃ κ : ℕ → Kernel (Field 2) Ω,
      (∀ n, IsMarkovKernel (κ n)) ∧ (∀ n, (μ.toMeasure ⊗ₘ κ n).snd = ν.toMeasure) ∧
      ∀ n, (μ.toMeasure ⊗ₘ κ n) {p | read b (k n) p.1 ≠
        read b (k n) (field S z (a n) p.2)} ≤ 1 - ENNReal.ofReal (fraction (k n)) := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure ν.toMeasure
  obtain ⟨k,hk,ht⟩ := lengths hS h hb
  have hm (n) : Measurable (field S z (a n)) := (lattice_scaled hS z _).1
  choose κ hc hν hq using fun n =>
    couple (μ := μ.toMeasure) (ν := ν.toMeasure) (Cell.measurable_read b (k n))
      ((Cell.measurable_read b (k n)).comp (hm n)) (fraction_nonneg _) (ht n)
  exact ⟨k,hk,κ,hc,hν,hq⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Coupling
end
