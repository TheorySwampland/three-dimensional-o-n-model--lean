module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Dose

/-! # One independent dose for each disjoint group

For the upper bound the private differences may be absorbed into an
arbitrary base table in the original amplitude range. Adding one
coordinate of the unit cube shifts every height in that group by the
same amount. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Height.Minimum Height.Distance
open scoped ProbabilityTheory ENNReal

variable {n : ℕ} {S : Fin n → Finset Site}

def shifted (S : Fin n → Finset Site) (a : Coefficient) (u : Fin n → ℝ) : Coefficient :=
  fun x => a x + ∑ i, if x ∈ S i then u i else 0

def baseRange (a : Coefficient) : Prop := ∀ x, a x ∈ Set.Icc (0 : ℝ) Height.amplitude

def jointDose (S : Fin n → Finset Site) (F : Coefficient → ℝ≥0∞) (C : ℝ≥0∞) : Prop :=
  ∀ a, baseRange a → (∫⁻ u in cube (Fin n), F (shifted S a u)) ≤ C

theorem measurable_shifted (S : Fin n → Finset Site) (a : Coefficient) :
    Measurable (shifted S a) := by
  refine Measurable.of_eval fun x => measurable_const.add (Finset.measurable_fun_sum _ ?_)
  intro i _
  by_cases h : x ∈ S i
  · simp only [ite_eq_left h]
    exact measurable_pi_apply _
  · simp only [ite_eq_right h]
    exact measurable_const

theorem baseRange_raw (η : Height.Table) : baseRange (raw η) := by
  intro x
  exact ⟨mul_nonneg Height.amplitude_pos.le (η x).property.1,
    mul_le_of_le_one_right Height.amplitude_pos.le (η x).property.2⟩

theorem baseRange_patch {a : Coefficient} (ha : baseRange a) {U : Finset Site}
    (i : ↥U) {d : Rest i} (hd : d ∈ cube {j : ↥U // j ≠ i}) :
    baseRange (patch U (dose i Height.amplitude d 0) a) := by
  intro x
  by_cases h : x ∈ U
  · rw [patch,dite_eq_left h]
    simpa only [zero_add] using dose_mem i Height.amplitude_pos.le hd 0 ⟨x,h⟩
  · rw [patch,dite_eq_right h]
    exact ha x

theorem shifted_at {x : Site} (h : Pairwise fun i j => Disjoint (S i) (S j))
    {i : Fin n} (hi : x ∈ S i) (a : Coefficient) (u : Fin n → ℝ) :
    shifted S a u x = a x + u i := by
  rw [shifted,Finset.sum_eq_single i]
  · rw [ite_eq_left hi]
  · intro j _ hj
    exact ite_eq_right (Finset.disjoint_left.mp (h hj.symm) hi)
  · simp

theorem shifted_bounded (h : Pairwise fun i j => Disjoint (S i) (S j))
    {a : Coefficient} (ha : baseRange a) {u : Fin n → ℝ} (hu : u ∈ cube (Fin n)) :
    Height.Minimum.bounded (shifted S a u) := by
  intro x
  by_cases hx : ∃ i, x ∈ S i
  · obtain ⟨i,hi⟩ := hx
    rw [shifted_at h hi]
    have hh := mem_cube.mp hu i
    exact ⟨add_nonneg (ha x).1 hh.1,by linarith [(ha x).2,hh.2,amplitude_le_one]⟩
  · have hn : ∀ i, x ∉ S i := not_exists.mp hx
    simp only [shifted,ite_eq_right (hn _),Finset.sum_const_zero,add_zero]
    exact ⟨(ha x).1, by linarith [(ha x).2,amplitude_le_one]⟩

theorem shifted_cons {S : Fin (n+1) → Finset Site}
    (h : Pairwise fun i j => Disjoint (S i) (S j)) (a : Coefficient)
    (i : ↥(S 0)) (d : Rest i) (t : ℝ) (u : Fin n → ℝ) :
    shifted S (patch (S 0) (dose i Height.amplitude d 0) a) (Fin.cons t u) =
      patch (S 0) (dose i Height.amplitude d t) (shifted (fun l => S l.succ) a u) := by
  funext x
  by_cases hx : x ∈ S 0
  · rw [shifted_at h hx,patch,patch,dite_eq_left hx,dite_eq_left hx,
      Fin.cons_zero,dose_add i d t]
  simp only [shifted,Fin.sum_univ_succ,patch,dite_eq_right hx,ite_eq_right hx,
    Fin.cons_succ,zero_add]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block
end
