module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Restriction.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Product

/-! Divisibility by the moving drift is tested only on homogeneous
diagonals. Restriction gives the coefficient equations on arbitrary
moving arcs. A specified multiplier retains its constant coefficient. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Restriction

open Asymptotics Filter Finset Meet Selection.Path FormalMultilinearSeries
open scoped Topology

variable {σ E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {l : Filter σ} {m : ℕ} {w : σ → ℝ}
  {v : σ → FormalMultilinearSeries ℝ ℝ E}
  {p q : σ → FormalMultilinearSeries ℝ E G}
  {f : σ → FormalMultilinearSeries ℝ E F}
  {A : σ → FormalMultilinearSeries ℝ E (F →L[ℝ] G)}

theorem bounded_pull (hv : BoundedCoeff l v) (hp : BoundedCoeff l p) (i : ℕ) :
    IsBoundedUnder (· ≤ ·) l (fun s => ‖pull p v s i‖) :=
  ((bounded_comp hv hp).term_le i (fun _ => (1:ℝ))).isBoundedUnder_le

theorem pull_sub (p q : σ → FormalMultilinearSeries ℝ E G) (v : σ → FormalMultilinearSeries ℝ ℝ E)
    (s : σ) (i : ℕ) :
    pull (fun j => p j - q j) v s i = pull p v s i - pull q v s i := by
  simp only [pull, coeff, FormalMultilinearSeries.comp, sum_apply, compAlongComposition_apply,
    FormalMultilinearSeries.sub_apply, _root_.sub_apply, sum_sub_distrib]

theorem pull_factor (h : Factor l w p f A) (hw : Tendsto w l (𝓝 0))
    (hn : ∀ᶠ s in l, 0 ≤ w s) (hv : BoundedCoeff l v) (h₀ : ∀ s, v s 0 = 0)
    (hp : BoundedCoeff l p) (hf : BoundedCoeff l f) (m : ℕ) :
    Tendsto (fun s => pull p v s m - coeffApply (pull A v s) (pull f v s) m) l (𝓝 0) := by
  have ht : Factor (testing l) (w ∘ Prod.snd) (p ∘ Prod.snd) (f ∘ Prod.snd) (A ∘ Prod.snd) := by
    refine ⟨bounded_change h.bounded visits, ?_⟩
    intro i N
    obtain ⟨C, hC, he⟩ := h.coeff i N
    exact ⟨C, hC, visits.eventually he⟩
  have ha := arg_order hv h₀ m
  have hs : Small (testing l) (arg v m) (w ∘ Prod.snd) :=
    ⟨ha.trans_tendsto parameter, hw.comp visits, visits.eventually hn⟩
  have herr : error (arg v m) (w ∘ Prod.snd) m 1 =o[testing l] power m := by
    have h₁ := ((ha.norm_left.pow (m+1)).trans_isLittleO (next m))
    have h₂ := negligible hw 0 m
    unfold error
    simpa only [Function.comp_apply, pow_one, power, pow_zero, one_smul] using
      h₁.add h₂
  have hu := (ht.evaluate (bounded_change hf visits) hs m 1).trans_isLittleO herr
  have he := (hu.add (composed_product hv h₀ h.bounded hf m)).sub (composed hv h₀ hp m)
  refine extract (u := fun i s => pull p v s i - coeffApply (pull A v s) (pull f v s) i)
    (m := m) (he.congr_left fun x => ?_) le_rfl
  simp only [sub_add_sub_cancel, sub_sub_sub_cancel_left, smul_sub, sum_sub_distrib, poly]

theorem pull_zero (h : Multiple l w p f) (hw : Tendsto w l (𝓝 0))
    (hn : ∀ᶠ s in l, 0 ≤ w s) (hv : BoundedCoeff l v) (h₀ : ∀ s, v s 0 = 0)
    (hp : BoundedCoeff l p) (hf : BoundedCoeff l f)
    (hz : ∀ i ≤ m, Tendsto (fun s => pull f v s i) l (𝓝 0)) :
    Tendsto (fun s => pull p v s m) l (𝓝 0) := by
  obtain ⟨A, ha⟩ := factor_iff.mp h
  have ht : Tendsto (fun s => coeffApply (pull A v s) (pull f v s) m) l (𝓝 0) := by
    rw [← show (∑ _i ∈ range (m+1), (0 : G)) = 0 from sum_const_zero]
    apply tendsto_finsetSum
    intro i _
    exact (hz _ (Nat.sub_le m i)).op_zero_isBoundedUnder_le
      (bounded_pull hv ha.bounded i) (fun x L => L x)
      (fun x L => (L.le_opNorm x).trans_eq (mul_comm _ _))
  simpa only [sub_add_cancel, zero_add] using (pull_factor ha hw hn hv h₀ hp hf m).add ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Restriction
