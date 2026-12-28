module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Resolvent.Perturb
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.Order
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Store each finite-window solution in a common space of bounded
sequences. The center pin and every interior equation hold in the
original units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Resolvent

open Green Real Filter Finset

open BoundedContinuousFunction

abbrev Sequence (H : Type*) [NormedAddCommGroup H] := BoundedContinuousFunction ℤ H

variable {H G X W : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {γ : ℝ} {n : ℕ} {S : Finset ℤ}

def interval (n : ℕ) : Finset ℤ := Icc (-(n:ℤ)) n

theorem member {i : ℤ} : i ∈ interval n ↔ i.natAbs ≤ n := by
  rw [interval,mem_Icc]
  omega

def singleton (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] (i : ℤ) :
    H →L[ℝ] Sequence H := by
  have hb (x : H) (j : ℤ) : ‖isolated i x j‖ ≤ ‖x‖ := by
    unfold isolated
    split
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
  let D : H →ₗ[ℝ] Sequence H :=
    { toFun := fun x => ofNormedAddCommGroupDiscrete (isolated i x) ‖x‖ (hb x)
      map_add' := by
        intro x y
        ext j
        change isolated i (x+y) j = isolated i x j + isolated i y j
        unfold isolated
        split <;> simp
      map_smul' := by
        intro c x
        ext j
        change isolated i (c • x) j = c • isolated i x j
        unfold isolated
        split <;> simp }
  exact D.mkContinuous 1 fun x => ((BoundedContinuousFunction.norm_le (norm_nonneg x)).mpr
    (hb x)).trans_eq (one_mul _).symm

/-- Store the solution on the window, keeping one extra layer for
the equations at the endpoints. -/
def store (n : ℕ) (D : ℤ → W →L[ℝ] H) : W →L[ℝ] Sequence H :=
  ∑ i ∈ interval (n+1), (singleton H i).comp (D i)

theorem store_apply (n : ℕ) (D : ℤ → W →L[ℝ] H) (x : W) (j : ℤ) :
    store n D x j = if j.natAbs ≤ n+1 then D j x else 0 := by
  rw [store, sum_apply]
  change BoundedContinuousFunction.evalCLM ℝ j
    (∑ i ∈ interval (n+1), ((singleton H i).comp (D i)) x) = _
  rw [map_sum]
  change ∑ i ∈ interval (n+1), (if j = i then D i x else 0) = _
  rw [sum_ite_eq]
  simp only [member]

def collect (X G : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (S : Finset ℤ) :
    X × Sequence G →L[ℝ] Data X G S :=
  (ContinuousLinearMap.fst ℝ X (Sequence G)).prod (ContinuousLinearMap.pi
    (fun j : ↥S => (BoundedContinuousFunction.evalCLM ℝ j.val).comp
      (ContinuousLinearMap.snd ℝ X (Sequence G))))

theorem collect_bound (hγ : 0 ≤ γ) (S : Finset ℤ) (f : X × Sequence G) :
    ‖tilt X G S (-γ) (collect X G S f)‖ ≤ ‖f‖ := by
  rw [Prod.norm_def (tilt X G S (-γ) (collect X G S f))]
  refine max_le (show ‖f.1‖ ≤ ‖f‖ by rw [Prod.norm_def f]; exact le_max_left _ _) ?_
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg f)).mpr fun i => ?_
  change ‖discount (-γ) i.val • f.2 i.val‖ ≤ _
  rw [norm_smul_of_nonneg (discount_pos _ _).le]
  have hd : discount (-γ) i.val ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ) (Nat.cast_nonneg _))
  exact (mul_le_of_le_one_left (norm_nonneg _) hd).trans
    ((f.2.norm_coe_le_norm i.val).trans (by rw [Prod.norm_def f]; exact le_max_right _ _))

/-- A tested equation on two consecutive layers, in ordinary units. -/
def observation (U V : ℤ → H →L[ℝ] G) (i : ℤ) : Sequence H →L[ℝ] G :=
  (V i).comp (BoundedContinuousFunction.evalCLM ℝ (i+1)) -
    (U i).comp (BoundedContinuousFunction.evalCLM ℝ i)

variable {L R : H →L[ℝ] G} {P : H →L[ℝ] X} {ρ K : ℝ}
    {M : Mode L R P ρ K} {U V : ℤ → H →L[ℝ] G}
    {C : Data X G (interval n) →L[ℝ] Data X G (interval n)}

def output (M : Mode L R P ρ K) (n : ℕ)
    (C : Data X G (interval n) →L[ℝ] Data X G (interval n)) :
    X × Sequence G →L[ℝ] Sequence H :=
  store n fun j => (solve M (interval n) j).comp (C.comp (collect X G (interval n)))

theorem output_apply (f : X × Sequence G) {i : ℤ} (hi : i.natAbs ≤ n+1) :
    output M n C f i = solve M (interval n) i (C (collect X G (interval n) f)) := by
  rw [output, store_apply, ite_eq_left hi]
  rfl

theorem output_center (h : ∀ f, test M (interval n) U V (C f) = f)
    (f : X × Sequence G) : P (output M n C f 0) = f.1 := by
  rw [output_apply f (by simp)]
  exact congrArg Prod.fst (h (collect X G (interval n) f))

theorem output_step (h : ∀ f, test M (interval n) U V (C f) = f)
    (f : X × Sequence G) {i : ℤ} (hi : i.natAbs ≤ n) :
    observation U V i (output M n C f) = f.2 i := by
  change V i (output M n C f (i+1)) - U i (output M n C f i) = _
  rw [output_apply f (by omega : (i+1).natAbs ≤ n+1),
    output_apply f (by omega : i.natAbs ≤ n+1)]
  exact congrFun (congrArg Prod.snd (h (collect X G (interval n) f))) ⟨i,member.mpr hi⟩

theorem output_bound (h : ∀ f, ‖tilt X G (interval n) (-γ) (C f)‖ ≤
      2 * ‖tilt X G (interval n) (-γ) f‖)
    (hγ : 0 < γ) (hρ : γ < ρ) (hK : 0 ≤ K) (M : Mode L R P ρ K) :
    ‖output M n C‖ ≤ 2 * cost γ ρ K ‖P‖ * exp (γ * (n+1:ℝ)) := by
  have hc := cost_nonneg hγ hρ hK (norm_nonneg P)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro i
  by_cases hi : i.natAbs ≤ n+1
  · let u := collect X G (interval n) f
    have he := (h u).trans (mul_le_mul_of_nonneg_left (collect_bound hγ.le _ f)
      (by norm_num : (0:ℝ) ≤ 2))
    have hd : discount γ i ≤ exp (γ*(n+1:ℝ)) := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hi) hγ.le)
    have hb := bound hγ hρ hK M (tilt X G (interval n) (-γ) (C u)) i
    rw [tilt_reverse] at hb
    rw [output_apply f hi]
    refine hb.trans ((mul_le_mul (mul_le_mul_of_nonneg_left he hc) hd
      (discount_pos _ _).le (by positivity)).trans_eq ?_)
    ring
  rw [output,store_apply,ite_eq_right hi,norm_zero]
  positivity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Resolvent
