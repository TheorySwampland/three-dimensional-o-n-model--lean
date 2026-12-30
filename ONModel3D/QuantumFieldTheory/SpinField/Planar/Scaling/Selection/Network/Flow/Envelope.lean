module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Expense
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The gap integral for two groups of points at different scales. The
coefficient of the logarithm of the ratio is the volume of a single unit ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open Volume MeasureTheory Set Metric
open QFTInfra.Foundation (Point radius)

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {r R ε D : ℝ}

/-- The exact gap integral of one spatial label. -/
theorem omega_single (c : Point 2) (hr : 0 < r) (hD : r ≤ D) :
    omega (fun _ : Unit => c) (fun _ => r) D = unitVolume * Real.log (D/r) := by
  let z := fun _ : Unit => c
  let s := fun _ : Unit => r
  have hs : Ioc 0 D ∩ Ici r = Icc r D := by
    ext u
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hr.trans_le h.1,h.2⟩,h.1⟩⟩
  have he : density z s = (Ici r).indicator (fun u => unitVolume * u⁻¹) := by
    funext u
    by_cases hu : r ≤ u
    · have hu₀ := hr.trans_le hu
      have hb : balls z s u = ball (center c) u := by
        refine Subset.antisymm ?_ (ball_subset z s () hu)
        intro x hx
        obtain ⟨i,_,h⟩ := mem_iUnion.mp hx
        exact h
      rw [indicator_of_mem (show u ∈ Ici r from hu),density,mass,hb,ball_volume _ hu₀]
      field_simp
    · rw [indicator_of_notMem (show u ∉ Ici r from hu),density,mass,balls_eq_empty z s (fun _ => lt_of_not_ge hu),
        measureReal_empty,zero_div]
  change (∫ u in Ioc 0 D, density z s u) = _
  rw [he,setIntegral_indicator measurableSet_Ici,hs,integral_Icc_eq_integral_Ioc,integral_const_mul,
    ← intervalIntegral.integral_of_le hD,integral_inv_of_pos hr (hr.trans_le hD)]

/-- A cover which supplies each center at an earlier scale dominates the
gap integral. -/
theorem omega_dom {z : ι → Point 2} {s : ι → ℝ} {z' : κ → Point 2} {s' : κ → ℝ}
    (h : ∀ i, ∃ j, z' j = z i ∧ s' j ≤ s i)
    (hs : ∀ i, 0 < s i) (hs' : ∀ j, 0 < s' j) (D : ℝ) :
    omega z s D ≤ omega z' s' D := by
  refine setIntegral_mono_on (Volume.integrable _ _ D hs) (Volume.integrable _ _ D hs')
    measurableSet_Ioc fun u _ => ?_
  refine div_le_div_of_nonneg_right (measureReal_mono ?_ (mass_finite z' s' u).ne) (by positivity)
  intro x hx
  obtain ⟨i,hi,hx⟩ := mem_iUnion.mp hx
  obtain ⟨j,hj,hji⟩ := h i
  exact mem_iUnion.mpr ⟨j,hji.trans hi,by rw [hj]; exact hx⟩

/-- Two groups of labels close to the center at their respective scales.
Each group adds a bounded cost independent of the ratio. -/
theorem omega_two (z : ι → Point 2) (s : ι → ℝ) (c : Point 2)
    (hr : 0 < r) (hrR : r ≤ R) (hD : R ≤ D) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (h : ∀ i, (radius (z i - c) ≤ r ∧ ε*r ≤ s i) ∨
      (radius (z i - c) ≤ R ∧ ε*R ≤ s i)) :
    omega z s D ≤ unitVolume * Real.log (D/r) +
      2 * (Fintype.card ι * (unitVolume * (Real.log (ε⁻¹) + 3))) := by
  have hR := hr.trans_le hrR
  let t (a : ℝ) (i : ι) : Point 2 := if radius (z i - c) ≤ a then z i else c
  have ht (a : ℝ) (ha : 0 < a) (i) : radius (t a i - c) ≤ a := by
    unfold t
    split_ifs with he
    · exact he
    · rw [sub_self]
      simpa [radius] using ha.le
  let z₀ := fun _ : Unit => c
  let s₀ := fun _ : Unit => r
  let z₁ := Sum.elim z₀ (t r)
  let s₁ := Sum.elim s₀ (fun _ : ι => ε*r)
  let z₂ := Sum.elim z₁ (t R)
  let s₂ := Sum.elim s₁ (fun _ : ι => ε*R)

  have hs : ∀ i, 0 < s i := fun i => (h i).elim
    (fun h => (mul_pos hε hr).trans_le h.2) fun h => (mul_pos hε hR).trans_le h.2
  have hs₁ : ∀ i, 0 < s₁ i := Sum.rec (fun _ => hr) fun _ => mul_pos hε hr
  have hs₂ : ∀ i, 0 < s₂ i := Sum.rec hs₁ fun _ => mul_pos hε hR
  have hd : omega z s D ≤ omega z₂ s₂ D := by
    refine omega_dom (fun i => ?_) hs hs₂ D
    rcases h i with hi | hi
    · exact ⟨.inl (.inr i),ite_eq_left hi.1,hi.2⟩
    · exact ⟨.inr i,ite_eq_left hi.1,hi.2⟩
  have h₁ := omega_append (z := z₀) (z' := t r) (s := s₀) (s' := fun _ : ι => ε*r)
    (fun _ => hr) () (ht r hr) le_rfl (mul_pos hε hr) (fun _ => le_rfl)
    (mul_le_of_le_one_left hr.le hε₁) (hrR.trans hD)
  have h₂ := omega_append (z := z₁) (z' := t R) (s := s₁) (s' := fun _ : ι => ε*R)
    hs₁ (.inl ()) (ht R hR) hrR (mul_pos hε hR) (fun _ => le_rfl)
    (mul_le_of_le_one_left hR.le hε₁) hD
  rw [show r/(ε*r) = ε⁻¹ by field_simp,omega_single c hr (hrR.trans hD)] at h₁
  rw [show R/(ε*R) = ε⁻¹ by field_simp] at h₂
  refine hd.trans (h₂.trans ((add_le_add_left h₁ _).trans_eq ?_))
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
