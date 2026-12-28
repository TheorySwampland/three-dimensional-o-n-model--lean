module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Minimum.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Local

/-! # The private layer after extending the selected heights

The table now takes values in ℝ so the replacement can also be evaluated
outside the original cube. Only the selected heights change, even on the
enlarged region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Minimum

open MeasureTheory
open scoped ENNReal

open QFTInfra.Foundation StatisticalMechanics
open Root (embed nearest)

abbrev Coefficient := Site → ℝ

def raw (b : Table) : Coefficient := fun j => amplitude * (b j).val

def patch (S : Finset Site) (v : ↥S → ℝ) (a : Coefficient) : Coefficient :=
  fun j => if h : j ∈ S then v ⟨j,h⟩ else a j

def observe (a : Coefficient) (x : Point 2) : ℝ :=
  1 + ∑ j ∈ active x, a j * window (x - embed j)

theorem measurable_raw : Measurable raw :=
  Measurable.of_eval fun i =>
    measurable_const.mul (measurable_subtypeVal.comp (measurable_pi_apply i))

theorem measurable_patch (S : Finset Site) :
    Measurable (fun p : (↥S → ℝ) × Coefficient => patch S p.1 p.2) := by
  apply Measurable.of_eval
  intro j
  by_cases hj : j ∈ S
  · simp only [patch,dite_eq_left hj]
    exact (measurable_pi_apply _).comp measurable_fst
  · simp only [patch,dite_eq_right hj]
    exact (measurable_pi_apply _).comp measurable_snd

theorem measurable_observe (x : Point 2) : Measurable fun a => observe a x :=
  measurable_const.add (Finset.measurable_fun_sum _ fun j _ =>
    (measurable_pi_apply j).mul measurable_const)

theorem raw_refill (S : Finset Site) (b : Table) (v : ↥S → unitInterval) :
    raw (refill S b v) = patch S (fun j => amplitude * (v j).val) (raw b) := by
  funext j
  by_cases hj : j ∈ S <;> simp [patch,raw,refill,hj]

theorem observe_raw (b : Table) (x : Point 2) : observe (raw b) x = value b x := by
  rw [value_eq_active, Finset.mul_sum]
  simp only [observe,raw,mul_assoc]

theorem patch_comm {S T : Finset Site} (h : Disjoint S T) (u : ↥S → ℝ)
    (v : ↥T → ℝ) (a : Coefficient) :
    patch S u (patch T v a) = patch T v (patch S u a) := by
  funext j
  by_cases hj : j ∈ S
  · simp only [patch,dite_eq_left hj,dite_eq_right (Finset.disjoint_left.mp h hj)]
  simp only [patch,dite_eq_right hj]

def bounded (a : Coefficient) : Prop := ∀ j, a j ∈ Set.Icc (0 : ℝ) 2

theorem bounded_raw (b : Table) : bounded (raw b) := by
  intro j
  exact ⟨mul_nonneg amplitude_pos.le (b j).property.1,
    (mul_le_mul_of_nonneg_left (b j).property.2 amplitude_pos.le).trans
      (by rw [mul_one]; linarith [amplitude_le_one])⟩

theorem bounded_patch {a : Coefficient} (ha : bounded a) {S : Finset Site} (i : ↥S)
    {d : Rest i} (hd : d ∈ cube {j : ↥S // j ≠ i}) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    bounded (patch S (dose i amplitude d t) a) := by
  intro j
  by_cases hj : j ∈ S
  · rw [patch,dite_eq_left hj]
    have h := dose_mem i amplitude_pos.le hd t ⟨j,hj⟩
    exact ⟨ht.1.trans h.1,h.2.trans (by linarith [ht.2,amplitude_le_one])⟩
  rw [patch,dite_eq_right hj]
  exact ha j

theorem observe_mem {a : Coefficient} (ha : bounded a) (x : Point 2) :
    observe a x ∈ Set.Icc (1 : ℝ) (1 + (box 5).card * 2) := by
  refine ⟨le_add_of_nonneg_right (Finset.sum_nonneg fun j _ =>
    mul_nonneg (ha j).1 (window_nonneg _)),add_le_add le_rfl ?_⟩
  calc
    _ ≤ ∑ _j ∈ active x, (2 : ℝ) :=
      Finset.sum_le_sum fun j _ => (mul_le_mul_of_nonneg_right (ha j).2
        (window_nonneg _)).trans ((mul_le_mul_of_nonneg_left (window_le_one _)
          (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (mul_one _))
    _ = (active x).card * (2 : ℝ) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_active x) (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Minimum
end
