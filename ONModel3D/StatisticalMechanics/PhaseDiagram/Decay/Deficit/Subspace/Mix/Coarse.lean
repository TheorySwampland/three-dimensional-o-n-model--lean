module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Linear
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.History.Moment
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Act

/-! Bessel bound for the coarse slots of the mixed table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Finset Table.Moment Table.Partition

variable {Ω I J : Type} [Fintype I] {S : Finset Site} {v : I → Site → ℝ}

/-- An orthonormal family on the completed layers. -/
structure Coordinates (S : Finset Site) (v : I → Site → ℝ) : Prop where
  unit : ∀ a, ∑ x ∈ S, v a x ^ 2 = 1
  orthogonal : ∀ a b, a ≠ b → ∑ x ∈ S, v a x * v b x = 0

/-- Going back from the orthonormal coordinates to the output sites. -/
def expand (v : I → Site → ℝ) (U : I → Ω → ℝ) (x : Site) (σ : Ω) : ℝ :=
  ∑ a, v a x * U a σ

theorem Coordinates.square (h : Coordinates S v) (u : I → ℝ) :
    ∑ x ∈ S, (∑ i, v i x * u i) ^ 2 = ∑ i, u i ^ 2 := by
  classical
  simp only [sq, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, sum_eq_single i]
  · have hu := h.unit i
    simp only [sq] at hu
    rw [show ∑ x ∈ S, v i x * u i * (v i x * u i) =
      (∑ x ∈ S, v i x * v i x) * (u i * u i) from by
        rw [sum_mul]
        exact sum_congr rfl fun _ _ => by ring, hu, one_mul]
  · intro j _ hj
    rw [show ∑ x ∈ S, v i x * u i * (v j x * u j) =
      (∑ x ∈ S, v i x * v j x) * (u i * u j) from by
        rw [sum_mul]
        exact sum_congr rfl fun _ _ => by ring, h.orthogonal i j hj.symm, zero_mul]
  · simp

theorem Coordinates.bound (h : Coordinates S v) :
    Bound (fun i (x : ↥S) => v i x) 1 := by
  refine bound_of_image zero_le_one fun u => ?_
  rw [one_mul, Table.Partition.size, sum_coe_sort S (fun x => (∑ i, v i x * u i) ^ 2), h.square]
  exact le_rfl

theorem Coordinates.many (h : Coordinates S v) (c : ℕ) :
    Bound (fun (a : Fin c → I) (x : Fin c → ↥S) => ∏ i, v (a i) (x i)) 1 := by
  simpa only [prod_const_one] using bound_pi (M := fun (_ : Fin c) i (x : ↥S) => v i x)
    (c := fun _ => 1) fun _ => h.bound

variable [MeasurableSpace Ω] {U : I → Ω → ℝ} {G : J → Ω → ℝ} {E F : (Ω → ℝ) → ℝ}

theorem expand_bounded (hU : ∀ i, Bounded (U i)) (x : Site) : Bounded (expand v U x) :=
  Bounded.sum _ fun i => (hU i).const_mul _

theorem expand_centered (hE : Expectation E) (hU : ∀ i, Bounded (U i)) (x : Site) (σ : Ω) :
    expand v U x σ - E (expand v U x) = ∑ i, v i x * (U i σ - E (U i)) := by
  unfold expand
  rw [hE.sum_smul univ (fun i => v i x) U fun i _ => hU i]
  simp only [mul_sub, sum_sub_distrib]

/-- The tensor product of the change of coordinates acts only on the coarse
slots of a mixed moment. -/
theorem expand_term (hE : Expectation E) (hF : Expectation F) (hU : ∀ i, Bounded (U i))
    (hG : ∀ y, Bounded (G y)) {c : ℕ} (x : Fin c → Site) (y : J) :
    F (fun σ => (∏ i, (expand v U (x i) σ - E (expand v U (x i)))) * G y σ) =
      ∑ a : Fin c → I, (∏ i, v (a i) (x i)) * F (term U G (fun i => E (U i)) a y) := by
  classical
  rw [← hF.sum_smul _ _ _ (fun a _ => term_bounded hU hG _ a y)]
  refine congrArg F (funext fun σ => ?_)
  simp only [expand_centered hE hU, Fintype.prod_sum, sum_mul, prod_mul_distrib, term, mul_assoc]

theorem Coordinates.mixed [Fintype J] (h : Coordinates S v)
    (hE : Expectation E) (hF : Expectation F) (hU : ∀ i, Bounded (U i)) (hG : ∀ y, Bounded (G y))
    (c : ℕ) :
    (∑ y, ∑ x : Fin c → ↥S, F (fun σ =>
      (∏ i, (expand v U (x i) σ - E (expand v U (x i)))) * G y σ) ^ 2) ≤
        mixedNorm U G E F c ^ 2 := by
  rw [mixedNorm, Real.sq_sqrt (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun y _ => ?_
  have hb := (h.many c).image fun a => F (term U G (fun i => E (U i)) a y)
  rw [one_mul] at hb
  have h' := pow_le_pow_left₀ (size_nonneg _) hb 2
  rw [size_sq, size_sq] at h'
  simpa only [expand_term (v := v) hE hF hU hG (fun i => ((_: Fin c → ↥S) i).val)] using h'

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
