module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Terminal.Evolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Terminal.Euler

/-! Scalar observations closed under differentiation by each control
direction form a single system. The labels may include derivatives of
arbitrarily high order. No uniform norm on all labels is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Terminal

open PowerSeries

structure Observation (ι α : Type) where
  seed : α → ℂ
  shift : α → ι → α
  row : ι → α

variable {ι α : Type} [Fintype ι] (T : Observation ι α)

def Observation.system : System ι (fun _ => α → ℂ) where
  initial := T.seed
  field r d y u z := ∑ i, y (r-d) (T.shift z i) * u i
  continuous r d u := continuous_pi fun z =>
    continuous_finsetSum _ fun i _ => by
      apply Continuous.mul
      · exact (continuous_apply (T.shift z i)).comp (continuous_apply (r-d))
      exact continuous_const
  read _ x i := x (T.row i)
  read_continuous _ _ := continuous_apply _

def Observation.series (A : Surface ι) (ρ : Degree → Degree → ℂ) (z : α) : Plane :=
  PowerSeries.mk fun j => PowerSeries.mk fun k =>
    T.system.solve ρ (control A) (j,k) z

theorem Observation.entry_series (A : Surface ι) (ρ : Degree → Degree → ℂ)
    (z : α) (r : Degree) :
    entry r (T.series A ρ z) = T.system.solve ρ (control A) r z := by
  rw [entry,series,coeff_mk,coeff_mk]

theorem Observation.initial (A : Surface ι) (ρ : Degree → Degree → ℂ) (z : α) :
    constantCoeff (constantCoeff (T.series A ρ z)) = T.seed z := by
  rw [← coeff_zero_eq_constantCoeff_apply,← coeff_zero_eq_constantCoeff_apply]
  change entry 0 (T.series A ρ z) = _
  rw [entry_series,System.start]
  rfl

private theorem smaller {r d : Degree} (hd : d ∈ (Finset.Iic r).erase 0) :
    total (r-d) < total r := by
  obtain ⟨hne,h⟩ := Finset.mem_erase.mp hd
  obtain ⟨h₁,h₂⟩ := Finset.mem_Iic.mp h
  have hpos : d.1 ≠ 0 ∨ d.2 ≠ 0 := by
    by_contra! hz
    exact hne (Prod.ext hz.1 hz.2)
  change r.1 - d.1 + (r.2 - d.2) < r.1 + r.2
  omega

private theorem sum_entry (r : Degree) (p : ι → Plane) :
    entry r (∑ i, p i) = ∑ i, entry r (p i) := by
  unfold entry
  rw [map_sum,map_sum]

theorem Observation.euler_at (A : Surface ι) (ρ : Degree → Degree → ℂ)
    (w : Degree → ℂ) (hw : w 0 = 0) (r : Degree)
    (hρ : ∀ d ≤ r, w r * ρ r d = w d) (z : α) :
    entry r (grade w (T.series A ρ z)) =
      entry r (∑ i, T.series A ρ (T.shift z i) * grade w (A (MvPowerSeries.X i))) := by
  rw [entry_grade,entry_series,sum_entry]
  simp only [entry_mul,entry_grade]
  rw [Finset.sum_comm,← Finset.sum_erase_add _ _ (show (0 : Degree) ∈ Finset.Iic r from
    Finset.mem_Iic.mpr (show (0 : Degree) ≤ r from bot_le))]
  simp only [hw,zero_mul,mul_zero,Finset.sum_const_zero,add_zero]
  by_cases hr : r = 0
  · subst r
    rw [hw,zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro d hd
    exfalso
    have := smaller hd
    exact Nat.not_lt_zero _ this
  rw [System.step _ _ _ hr,Finset.sum_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Pi.smul_apply,smul_eq_mul,← mul_assoc,hρ d (Finset.mem_Iic.mp (Finset.mem_of_mem_erase hd))]
  change w d * (∑ i, lower r (T.system.solve ρ (control A)) (r-d) (T.shift z i) *
    control A d i) = _
  rw [show lower r (T.system.solve ρ (control A)) (r-d) = T.system.solve ρ (control A) (r-d)
    from ite_eq_left (smaller hd),Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [entry_series,mul_left_comm]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Terminal
end
