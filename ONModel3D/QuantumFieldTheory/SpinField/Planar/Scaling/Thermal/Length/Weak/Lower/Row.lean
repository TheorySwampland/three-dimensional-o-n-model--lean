module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Lower.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Loss.Subwindow

/-! A row whose ordinary response sum is small after depletion
has already spent a fixed amount of the magnetic clock. Only the
part of that row near the sampled site is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open Critical NonGaussian NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)

namespace Lower

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : Bridge.Graph I E) (P : Site → I) {q u r : I → ℝ} {b : I}
    {β f : ℝ} {s B m : ℕ} {x : Site}

theorem room (hx : ‖x‖ + m ≤ (3:ℝ)*s) {v : Site} (hv : v ∈ box m) :
    x + v ∈ box (3*s) := by
  rw [mem_box_norm]
  push_cast
  exact (norm_add_le _ _).trans ((add_le_add le_rfl (mem_box_norm.mp hv)).trans hx)

theorem row (hβ : β ∈ Set.Ioc 0 betaChi) (hB : 1 ≤ B) (hm : 1 ≤ m) (hms : m ≤ s)
    (hs : s ≤ 2*B*m) (hc : 54 * slidingConstant * expense * m ≤ s)
    (hx : ‖x‖ + m ≤ (3:ℝ)*s)
    (hq : 0 ≤ q) (hu : 0 ≤ u) (hu' : u ≤ 1) (ht : ∀ i, i ≠ b → u i = 1)
    (hb : 0 < q b) (hr : 0 ≤ r) (hR : r ≤ q) (he : r b = q b)
    (hf : f^2 / q b ≤ level β s ^ 2)
    (hcap : ∀ i ∈ box (3*s), response G q (P i) b ≤ f)
    (hl : ∀ v ∈ box m, spinTwoPoint (XY.freeState β) v ≤
      response G (u*q) (P x) (P (x+v)) + 12 * axial (XY.freeState β) s) :
    2 * (portion B * X β s) ≤ (∑ y ∈ box (3*s), response G (u*r) (P x) (P y)) +
      ∑ y ∈ box (3*s), (response G q (P x) (P y) - response G r (P x) (P y)) := by
  let err := 12 * axial (XY.freeState β) s + level β s ^ 2
  have hx' : x ∈ box (3*s) := by
    have hz := room hx (v := 0) (by simp [mem_box_norm])
    rwa [add_zero] at hz
  have h₀ : 2 * (portion B * X β s) ≤
      ∑ v ∈ box m, (spinTwoPoint (XY.freeState β) v - err) := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
    change _ ≤ X β m - _
    unfold err
    linarith only [lower hβ hB hm hms hs,paid hβ hm hms hc]
  rw [← Finset.sum_add_distrib]
  refine h₀.trans (Finset.sum_le_sum_of_injOn (fun v => x+v)
    (fun _ _ _ _ h => add_left_cancel h) ?_ (fun v hv => ?_) ?_)
  · intro y hy
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    exact room hx hv
  · have ha := Loss.point G hq hu hu' ht hb hr hR he _ _
      (hcap x hx') (hcap _ (room hx hv))
    unfold err
    linarith only [hf,hl v hv,ha]
  · exact fun _ _ _ => add_nonneg (response_nonneg ..) (sub_nonneg.mpr (response_mono G hR _ _))

theorem count (hβ : β ∈ Set.Ioc 0 betaChi) (hB : 6 ≤ B)
    (hc : 54 * slidingConstant * expense ≤ B) (hs : B ≤ s)
    {D : Finset Site} (hx : ∀ i ∈ D, ‖i‖ + (↑(s/B : ℕ) : ℝ) ≤ 3*(s:ℝ))
    (hq : 0 ≤ q) (hu : 0 ≤ u) (hu' : u ≤ 1) (ht : ∀ i, i ≠ b → u i = 1)
    (hb : 0 < q b) (hr : 0 ≤ r) (hR : r ≤ q) (he : r b = q b)
    (hf : f^2 / q b ≤ level β s ^ 2)
    (hcap : ∀ i ∈ box (3*s), response G q (P i) b ≤ f)
    (hl : ∀ i ∈ D, ∀ v ∈ box (s/B), spinTwoPoint (XY.freeState β) v ≤
      response G (u*q) (P i) (P (i+v)) + 12 * axial (XY.freeState β) s) :
    ((D.filter (fun i => (∑ j ∈ box (3*s), response G (u*r) (P i) (P j)) <
      portion B * X β s)).card:ℝ) * (portion B * X β s) ≤ Loss.damage G q (box (3*s)) P r := by
  let m := s/B
  have hp : 0 < B := by omega
  have hm : 1 ≤ m := (Nat.le_div_iff_mul_le hp).mpr (by simpa using hs)
  have hms : m ≤ s := Nat.div_le_self _ _
  have h₀ : s ≤ 2*B*m := by
    have he' := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self m)
    exact (he'.le.trans (Nat.mul_le_mul_right B (show m+1 ≤ 2*m by omega))).trans_eq (by ring)
  have h₁ : 54 * slidingConstant * expense * m ≤ s :=
    (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) m)).trans
      (by exact_mod_cast Nat.mul_div_le s B)
  let U := D.filter (fun i => (∑ j ∈ box (3*s), response G (u*r) (P i) (P j)) <
    portion B * X β s)
  have hs' : U ⊆ box (3*s) := by
    intro i hi
    rw [mem_box_norm]
    push_cast
    exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (hx i (Finset.mem_filter.mp hi).1)
  rw [← nsmul_eq_mul,← Finset.sum_const,Loss.damage]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs' (fun _ _ _ =>
    Finset.sum_nonneg fun _ _ => sub_nonneg.mpr (response_mono G hR _ _)))
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨hi',ht'⟩ := Finset.mem_filter.mp hi
  have h := row G P hβ hp hm hms h₀ h₁ (hx i hi') hq hu hu' ht hb hr hR he hf hcap (hl i hi')
  linarith only [h,ht']

end Lower
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
