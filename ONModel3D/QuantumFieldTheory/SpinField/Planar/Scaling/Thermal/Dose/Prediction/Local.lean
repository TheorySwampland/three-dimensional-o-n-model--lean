module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction.Observe

/-! Local prediction estimates needed at order at most K. The large
shell estimate is the coarse root-weight version of the second line
of (3). The microscopic case uses a bound on a single variable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction

open Cumulant Forest Finset MeasureTheory Stress.Fixed
open StatisticalMechanics.PhaseDiagram (LatticeBond)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {T : ℕ → ℝ}
  {M R K k n : ℕ} {B η a C H U : ℝ} {A : Finset (Label n)} {z : Label n}
  {x : Label n → LatticeBond} {r : Label n → ℝ}

/-- The two local inputs depend on a bounded number of spins. -/
def Local (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℕ → ℝ)
    (M R K k : ℕ) (a H : ℝ) : Prop :=
  ∀ {n : ℕ} (x : Label n → LatticeBond) (flag : Bool) (j : Fin 2) (A : Finset (Label n)),
    A.card ≤ K → ∀ z ∈ A, ∀ m : ℕ, k ≤ m →
      (∀ i ∈ A, ∀ l ∈ A, (k : ℝ) * gap (x i) (x l) ≤ m) →
        ∃ t : Cumulant.Tree (Label n), t.Fits A ∧
          prediction (observe (x z).1 (group ν T M R K x flag j A)) m ≤
            H * t.product R a x A * mark R a m

def Single (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℕ → ℝ)
    (M R K : ℕ) (a U : ℝ) : Prop :=
  ∀ {n : ℕ} (x : Label n → LatticeBond) (flag : Bool) (j : Fin 2)
    (i : Label n) (σ : SpinConfiguration 2),
    |group ν T M R K x flag j {i} σ| ≤ U * mark R a 1

def cost (k : ℕ) (η a C H U : ℝ) : ℝ :=
  max 1 (max (C * H) U * mark 1 a (scale k η))

theorem cost_pos (k : ℕ) (η a C H U : ℝ) : 0 < cost k η a C H U :=
  zero_lt_one.trans_le (le_max_left ..)

theorem Local.active_bound (hl : Local ν T M R K k a H) (hR : 0 < R)
    (ha : 0 ≤ a) (hC : 0 < C) (hH : 0 ≤ H) (U : ℝ) (hr : Near R K x r)
    (hk : 0 < k) (hb : 64 * (k : ℝ) ≤ B) (hη : 0 < η)
    (hA : A.card ≤ K) (hz : z ∈ A) (hm : k ≤ radius B η x r A)
    (flag : Bool) (j : Fin 2) :
    ∃ t : Cumulant.Tree (Label n), t.Fits A ∧
      C * prediction (observe (x z).1 (group ν T M R K x flag j A)) (radius B η x r A) ≤
        (cost k η a C H U)^A.card * branch R a x r t A := by
  obtain ⟨t,ht,hp⟩ := hl x flag j A hA z hz _ hm
    (fun _ hi _ hj => shell_large hk hb hm hi hj)
  have h1 := mark_transfer hR ha (scale_pos hk hη) (hr.1 t.root).1
    (scale_active hk hm ht.1)
  have h2 : C * H * mark 1 a (scale k η) ≤ (cost k η a C H U)^A.card := by
    refine (mul_le_mul_of_nonneg_right (le_max_left _ U) (Real.exp_pos _).le).trans
      ((le_max_right 1 _).trans ?_)
    exact le_self_pow₀ (le_max_left ..) (card_pos.mpr ⟨z,hz⟩).ne'
  have hp' : 0 ≤ t.product R a x A := (Real.exp_pos _).le
  refine ⟨t,ht,(mul_le_mul_of_nonneg_left hp hC.le).trans ?_⟩
  calc
    _ ≤ C * (H * t.product R a x A * (mark 1 a (scale k η) * mark R a (r t.root))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) hC.le
    _ = C * H * mark 1 a (scale k η) * branch R a x r t A := by unfold branch; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 (branch_pos ..).le

theorem Single.small_bound (hu : Single ν T M R K a U)
    (hR : 0 < R) (ha : 0 ≤ a) (hU : 0 ≤ U) (C H : ℝ) (hr : Near R K x r)
    (hk : 0 < k) (hb : 64 * (k : ℝ) ≤ B) (hη : 0 < η)
    (hz : z ∈ A) (hm : radius B η x r A < k) (flag : Bool) (j : Fin 2) :
    ∃ t : Cumulant.Tree (Label n), t.Fits A ∧
      ∀ σ, |observe (x z).1 (group ν T M R K x flag j A) σ| ≤
        (cost k η a C H U)^A.card * branch R a x r t A := by
  have h1 := mark_transfer hR ha (scale_pos hk hη) (hr.1 z).1 (scale_inactive hk hm hz)
  have h2 : U * mark 1 a (scale k η) ≤ cost k η a C H U :=
    (mul_le_mul_of_nonneg_right (le_max_right (C*H) U) (Real.exp_pos _).le).trans
      (le_max_right ..)
  obtain rfl := shell_single hk hb hm hz
  let t : Cumulant.Tree (Label n) := ⟨z,id,fun _ => 0⟩
  refine ⟨t,by simp [Cumulant.Tree.Fits,t],fun σ => ?_⟩
  have hp : branch R a x r t {z} = mark R a (r z) := by
    simp [branch,Cumulant.Tree.product,Cumulant.Tree.link,t]
  rw [card_singleton,pow_one,hp,observe]
  refine (hu x flag j z _).trans ((mul_le_mul_of_nonneg_left h1 hU).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction
end
