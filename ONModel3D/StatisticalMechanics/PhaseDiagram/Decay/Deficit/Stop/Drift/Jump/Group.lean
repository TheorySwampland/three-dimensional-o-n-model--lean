module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Jump.Pick

/-! The seventh norm of an inserted synthesis operator on the terminal group. The
first mark is paid either by the selected slots or by the remaining slots. See onset/jump.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint

open Matrix Finset Schatten Endpoint Ladder
open Report (Record)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk (Entry)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert (Scale Pick Old)
open scoped Classical

variable {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  {K J d u r : ℕ} {site : Fin K → V} {m : ℕ} {v z ρ : ℝ} {j : Fin K} {I : Option (Set V)}
  {χ : Cell J K V → ℝ} {U : (Fin d → V) → ℝ}
  {Z Z' : Entry V → C → ℝ} {G : Pair.Form V}

theorem gram_sqrt {p : ℝ} (hp : 2 ≤ p) (N : Matrix V C ℝ) :
    norm p N = √(norm (p/2) (N * Nᵀ)) := by
  have h := norm_transpose_mul_self (show 1 ≤ p/2 by linarith) Nᵀ
  rw [transpose_transpose,mul_div_cancel₀ p two_ne_zero,Schatten.norm_transpose (by linarith)] at h
  rw [h,Real.sqrt_sq (norm_nonneg _ _)]

theorem Suborder.norm_base (h : Suborder site m v j I χ r (Pair.value G) ρ z)
    (hZ : Realizes J G Z) :
    norm 7 (weighted j χ Z) ≤ ρ * z := by
  rw [gram_sqrt (by norm_num),hZ.gram]
  exact h.full

/-- The selected synthesis, with the mark on the low factor when it is removed. -/
theorem Suborder.norm_selected [NeZero d] (h : Suborder site m v j I χ r (Pair.value G) ρ z)
    (hZ : Realizes J G Z) (hv : 0 < v) (hd : d ≤ 3) (hu : d+u = r) (S : Pick d u)
    {a a' : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a') (hz : 0 ≤ z) (hρ : 0 ≤ ρ)
    (hU : lowMass site m j none U ≤ (v^d * a)^2)
    (hU' : lowMass site m j I U ≤ (v^d * a')^2) :
    norm 7 (selected j χ (hu.trans_le h.last) S U Z) ≤ ρ * (a*z + a') := by
  obtain ⟨w,hw,hn⟩ := h.lower d hd u hu S
  have hj := h.last
  have hn' : norm 7 (Matrix.of fun y c => w y * Z ⟨u,y⟩ c) ≤ if removed S then ρ else ρ * z := by
    rw [gram_sqrt (by norm_num),hZ.reduced (by omega : u ≤ J) w]
    exact hn
  by_cases ht : removed S
  · rw [ite_eq_left ht] at hn'
    refine (hw.norm_le hv ha' (by simpa only [Lift.tag,ht,ite_true] using hU') Z).trans ?_
    exact (mul_le_mul_of_nonneg_left hn' ha').trans (by nlinarith [mul_nonneg hρ (mul_nonneg ha hz)])
  · rw [ite_eq_right ht] at hn'
    refine (hw.norm_le hv ha (by simpa [Lift.tag,ht] using hU) Z).trans ?_
    exact (mul_le_mul_of_nonneg_left hn' ha).trans (by nlinarith [mul_nonneg hρ ha'])

/-- Count at most the third power of the group order for a homogeneous insertion. -/
theorem Suborder.norm_added [NeZero d] (h : Suborder site m v j I χ r (Pair.value G) ρ z)
    (hZ : Realizes J G Z) (hv : 0 < v) (hd : d ≤ 3) (h' : Lift.Adds U Z Z')
    {a a' : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a') (hz : 0 ≤ z) (hρ : 0 ≤ ρ)
    (hU : lowMass site m j none U ≤ (v^d * a)^2)
    (hU' : lowMass site m j I U ≤ (v^d * a')^2) :
    norm 7 (weighted j χ Z') ≤ (r:ℝ)^3 * (ρ * (a*z + a')) := by
  have hr := h.order
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show d ≤ r by omega)
  refine (norm_weighted_le ⟨d+u,Nat.lt_succ_of_le (hu.symm.trans_le h.last)⟩
    (fun a ha => (h.support a ha).trans hu) j Z').trans ?_
  rw [fixedRows_adds j χ _ h']
  refine (Schatten.norm_sum_le (by norm_num) _ _).trans ?_
  refine (sum_le_sum (s := univ) fun S _ =>
    h.norm_selected hZ hv hd hu.symm S ha ha' hz hρ hU hU').trans ?_
  rw [sum_const,card_univ,Pick.card_pick,nsmul_eq_mul,← hu]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact_mod_cast (Nat.choose_le_pow r d).trans (pow_le_pow_right₀ (by omega : 1 ≤ r) hd)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
