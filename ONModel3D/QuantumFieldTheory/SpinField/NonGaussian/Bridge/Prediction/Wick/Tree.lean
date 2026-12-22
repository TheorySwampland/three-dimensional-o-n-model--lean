module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Wick.Reading

/-! Induction over the finite sequence of phase choices. Only one
real constraint is imposed at each split. Every other linear reading
is preserved by averaging the two signs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Wick

open scoped ComplexConjugate
variable {I : Type} [DecidableEq I] [Fintype I]

def run (r : ℝ) : List (I → ℂ) → Operator I
  | [] => 1
  | v::l => run r l * tick r v

def growth (r : ℝ) (L : List (I → ℂ)) :=
  (L.map (fun v => 1 + (r^2)⁻¹ * expense v)).prod

def budget (r : ℝ) (L : List (I → ℂ)) (i j : I) :=
  (L.map (fun v => (r^2)⁻¹ * (‖v i‖ * ‖v j‖))).sum

variable {r : ℝ} {C : I → I → ℝ} {L : List (I → ℂ)} {v d : I → ℂ} {p : Branch I}
    {a : ℝ} {S : Finset I}

omit [DecidableEq I] in
theorem growth_nonneg (r : ℝ) (L : List (I → ℂ)) : 0 ≤ growth r L := by
  induction L with
  | nil => simp [growth]
  | cons v L ih =>
    rw [growth,List.map_cons,List.prod_cons]
    exact mul_nonneg (add_nonneg zero_le_one
      (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (expense_nonneg v))) ih

theorem fee_nonneg (hc : ∀ i j, 0 ≤ C i j) (d e : I → ℂ) (S : Finset I) :
    0 ≤ fee C d e S :=
  Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg (d i))
    (path_nonneg hc (fun _ => mul_nonneg zero_le_two (size_nonneg _))
      (fun _ => zero_le_one) S i)

omit [Fintype I] in
theorem within (hb : ∀ i j, ‖p.Q i j‖ + budget r (v::L) i j ≤ C i j)
    {t : ℂ} (ht : ‖t‖^2 = (r^2)⁻¹) (i j : I) :
    ‖(p.step v t).Q i j‖ + budget r L i j ≤ C i j := by
  simp only [Branch.step,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  refine (add_le_add (norm_sub_le _ _) le_rfl).trans ?_
  rw [norm_mul,norm_mul,norm_pow,ht,mul_assoc,add_assoc]
  exact hb i j

theorem adapt (hr : 1 ≤ r) (hc : ∀ i j, 0 ≤ C i j) (e : I → ℂ)
    (hb : ∀ i j, ‖p.Q i j‖ + budget r L i j ≤ C i j)
    (h : (pin S d a (run r L (pair p.z p.z))).re = 0) :
    gap C d e S a (run r L (pair p.z p.z)) ≤
      fee C d e S / r * growth r L * p.energy r := by
  have hp := zero_lt_one.trans_le hr
  induction L generalizing p with
  | nil =>
    have hu (i j) : ‖p.Q i j‖ ≤ C i j := by simpa [budget] using hb i j
    exact (leaf p hp hu e h).trans_eq (by simp [growth]; ring)
  | cons v L ih =>
    let F := (pin S d a).comp (run r L).toLinearMap
    obtain ⟨t,ht,havg,h₁,h₂⟩ := phase_pair p.z v hp F
    let X := run r L (pair (p.step v t).z (p.step v t).z)
    let Y := run r L (pair (p.step v (-t)).z (p.step v (-t)).z)
    have ha : run r (v::L) (pair p.z p.z) = blend X Y := by
      change run r L (tick r v (pair p.z p.z)) = _
      rw [havg,op_blend]
      rfl
    have hx := ih (p := p.step v t) (within hb ht) (h₁.trans h)
    have hy := ih (p := p.step v (-t)) (within hb (by rw [norm_neg,ht])) (h₂.trans h)
    have hn := mul_nonneg (div_nonneg (fee_nonneg hc d e S) hp.le) (growth_nonneg r L)
    have hu := mul_le_mul_of_nonneg_left (p.energy_avg v t hr ht) hn
    rw [ha,gap_blend]
    have he : growth r (v::L) = (1 + (r^2)⁻¹ * expense v) * growth r L := rfl
    rw [he]
    unfold X Y
    linarith only [hu,hx,hy]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Wick
end
