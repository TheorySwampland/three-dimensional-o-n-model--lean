module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Jump.Gram
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix

/-! A single choice of deleted slots in the terminal group. See onset/jump.md (4), (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint

open Matrix Finset Schatten Endpoint Ladder
open Report (Record)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk (Entry)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert (Scale Pick Old)
open scoped Classical

variable {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  {K J d u : ℕ} {site : Fin K → V} {m : ℕ} {v : ℝ} {j : Fin K} {I : Option (Set V)}
  {χ : Cell J K V → ℝ} {w : (Fin u → V) → ℝ} {U : (Fin d → V) → ℝ}
  {Z : Entry V → C → ℝ}

/-- The square mass before adding the independent endpoints. -/
def lowMass (site : Fin K → V) (m : ℕ) (j : Fin K) (I : Option (Set V))
    (U : (Fin d → V) → ℝ) : ℝ :=
  ∑ x, (if Marked I x then alive site m x (j.val+1) else 0) * U x^2

/-- The weighted synthesis in one fixed order. -/
def fixedRows (i : Fin (J+1)) (χ : Cell J K V → ℝ) (j : Fin K) (Z : Entry V → C → ℝ) :
    Matrix ((Fin i.val → V) × Fin (K+1)) C ℝ :=
  Matrix.of fun x c => if j.val < x.2.val then χ ⟨i,x⟩ * Z ⟨i.val,x.1⟩ c else 0

omit [DecidableEq V] in
theorem norm_weighted_le (i : Fin (J+1)) (hs : ∀ a, χ a ≠ 0 → a.1.val = i.val)
    (j : Fin K) (Z : Entry V → C → ℝ) :
    norm 7 (weighted j χ Z) ≤ norm 7 (fixedRows i χ j Z) := by
  refine (norm_le_of_values (by norm_num : (2:ℝ) ≤ 7) zero_le_one
    (N := weighted j χ Z) (M := fixedRows i χ j Z) ?_).trans_eq (by rw [Real.sqrt_one,one_mul])
  intro z
  rw [one_mul,dotProduct,dotProduct,Fintype.sum_sigma,sum_eq_single_of_mem i (mem_univ i)]
  · exact le_rfl
  · intro i' _ hi'
    refine sum_eq_zero fun x _ => ?_
    have h : χ ⟨i',x⟩ = 0 := by_contra fun hn => hi' (Fin.ext (hs _ hn))
    simp [mulVec,dotProduct,weighted,h]

/-- The contribution to one order from one split between new and old slots. -/
def selected (j : Fin K) (χ : Cell J K V → ℝ) (hr : d+u ≤ J) (S : Pick d u)
    (U : (Fin d → V) → ℝ) (Z : Entry V → C → ℝ) :
    Matrix ((Fin (d+u) → V) × Fin (K+1)) C ℝ :=
  Matrix.of fun x c => if j.val < x.2.val then
    χ ⟨⟨d+u,Nat.lt_succ_of_le hr⟩,x⟩ * U (S.split x.1).1 * Z ⟨u,(S.split x.1).2⟩ c else 0

omit [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] in
theorem fixedRows_adds (j : Fin K) (χ : Cell J K V → ℝ) (hr : d+u ≤ J)
    {Z' : Entry V → C → ℝ} (h : Lift.Adds U Z Z') :
    fixedRows ⟨d+u,Nat.lt_succ_of_le hr⟩ χ j Z' = ∑ S : Pick d u, selected j χ hr S U Z := by
  ext x c
  simp only [fixedRows,of_apply,h.2,Matrix.sum_apply,selected,mul_sum,mul_assoc]
  split_ifs <;> simp_all only [sum_const_zero]

omit [DecidableEq C] in
theorem Subweight.dot_le [NeZero d] {S : Pick d u} {hr : d+u ≤ J}
    (hw : Subweight site m v j I χ S hr w) (U : (Fin d → V) → ℝ) (Z : Entry V → C → ℝ)
    (z : C → ℝ) :
    let N := selected j χ hr S U Z
    let M := Matrix.of fun y c => w y * Z ⟨u,y⟩ c
    (N *ᵥ z) ⬝ᵥ (N *ᵥ z) ≤ (((v^d)⁻¹)^2 * lowMass site m j (Lift.tag I (removed S)) U) *
      ((M *ᵥ z) ⬝ᵥ (M *ᵥ z)) := by
  dsimp only
  rw [dotProduct,dotProduct,Fintype.sum_prod_type,← Equiv.sum_comp S.split.symm,
    Fintype.sum_prod_type,lowMass,mul_sum (univ : Finset (Fin d → V)),sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  let t := (Z ⟨u,y⟩) ⬝ᵥ z
  have h₁ : ((Matrix.of fun y c => w y * Z ⟨u,y⟩ c) *ᵥ z) y = w y * t := by
    simp [t,mulVec,dotProduct,mul_sum,mul_assoc]
  have h₂ (e : Fin (K+1)) : (selected j χ hr S U Z *ᵥ z) (S.split.symm (x,y),e) =
      if j.val < e.val then χ ⟨⟨d+u,Nat.lt_succ_of_le hr⟩,(S.split.symm (x,y),e)⟩ * U x * t else 0 := by
    by_cases h : j.val < e.val <;> simp [t,mulVec,dotProduct,selected,h,mul_sum,mul_assoc]
  rw [h₁]
  simp only [h₂,← sq,ite_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
  rw [← sum_filter]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (hw x y) (sq_nonneg (U x * t))).trans_eq ?_)
  · rw [sum_mul]
    exact sum_le_sum fun _ _ => le_of_eq (by ring)
  · ring

theorem Subweight.norm_le [NeZero d] {S : Pick d u} {hr : d+u ≤ J} {a : ℝ}
    (hw : Subweight site m v j I χ S hr w) (hv : 0 < v) (ha : 0 ≤ a)
    (hU : lowMass site m j (Lift.tag I (removed S)) U ≤ (v^d * a)^2) (Z : Entry V → C → ℝ) :
    norm 7 (selected j χ hr S U Z) ≤
      a * norm 7 (Matrix.of fun y c => w y * Z ⟨u,y⟩ c) := by
  refine (norm_le_of_values (by norm_num) (sq_nonneg a) ?_).trans_eq
    (by rw [Real.sqrt_sq ha])
  intro z
  refine (hw.dot_le U Z z).trans (mul_le_mul_of_nonneg_right ?_ (show 0 ≤ _ from sum_nonneg fun _ _ => mul_self_nonneg _))
  refine (mul_le_mul_of_nonneg_left hU (sq_nonneg _)).trans_eq ?_
  rw [← mul_pow,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
