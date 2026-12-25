module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Expansion
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Torus
import ONModel3D.StatisticalMechanics.LeeYang.ExpIntegral

/-! Lower bound for the double pairing of two neighbours, large-charge/tensorhardy.md,
section on axis sums. Two factors of the expansion of one bond reproduce the
pairing, and every other term is nonnegative, also with that bond removed. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Axis

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical
open scoped InnerProductSpace

variable {N : ℕ+} {T : Type} [Fintype T] {n : ℕ}

private theorem inner_expand (a b : Spin N) : ⟪a.val,b.val⟫_ℝ = ∑ k, a.val k * b.val k := by
  rw [real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
  simp

private theorem integrable {f : (T → Spin N) → ℝ} (hf : Continuous f) :
    Integrable f (spinProduct N T) :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

omit [Fintype T] in
private theorem continuous_pair (x y : T) :
    Continuous fun η : T → Spin N => ⟪(η x).val,(η y).val⟫_ℝ :=
  (continuous_subtypeVal.comp (continuous_apply x)).inner (𝕜 := ℝ)
    (continuous_subtypeVal.comp (continuous_apply y))

omit [Fintype T] in
private theorem four (a b c d : Fin N) (x y z w : T) (η : T → Spin N) :
    monomial ![a,b,c,d] ![x,y,z,w] η =
      (η x).val a * (η y).val b * (η z).val c * (η w).val d := by
  simp only [monomial,Fin.prod_univ_four]
  rfl

omit [Fintype T] in
private theorem eight (a b c d a' b' c' d' : Fin N) (x y z w x' y' z' w' : T) (η : T → Spin N) :
    monomial ![a,b,c,d,a',b',c',d'] ![x,y,z,w,x',y',z',w'] η =
      (η x).val a * (η y).val b * (η z).val c * (η w).val d *
        (η x').val a' * (η y').val b' * (η z').val c' * (η w').val d' := by
  simp only [monomial,Fin.prod_univ_eight]
  rfl

/-- Powers of one pairing preserve the positivity of moments. -/
private theorem power_nonneg {E : Type} [Fintype E] (u v : E → T) (J : E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) {G : (T → Spin N) → ℝ} (hG : Continuous G)
    (h : ∀ η, G η = ∑ e, J e * ⟪(η (u e)).val,(η (v e)).val⟫_ℝ) (x y : T) (k : ℕ)
    (l : Fin n → Fin N) (z : Fin n → T) :
    0 ≤ ∫ η, monomial l z η * ⟪(η x).val,(η y).val⟫_ℝ ^ k * Real.exp (G η) ∂spinProduct N T := by
  induction k generalizing n with
  | zero => simpa only [pow_zero,mul_one] using integral_monomial_exp_nonneg u v J hJ hG h l z
  | succ k ih =>
    let L (a : Fin N) : Fin (n+2) → Fin N := Fin.cons a (Fin.cons a l)
    let Z : Fin (n+2) → T := Fin.cons x (Fin.cons y z)
    have he (η : T → Spin N) : monomial l z η * ⟪(η x).val,(η y).val⟫_ℝ ^ (k+1) * Real.exp (G η) =
        ∑ a, monomial (L a) Z η * ⟪(η x).val,(η y).val⟫_ℝ ^ k * Real.exp (G η) := by
      rw [pow_succ,← Finset.sum_mul,← Finset.sum_mul]
      have hs : ∑ a, monomial (L a) Z η = monomial l z η * ⟪(η x).val,(η y).val⟫_ℝ := by
        rw [inner_expand,Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [L,Z,monomial,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
        ring
      rw [hs]
      ring
    have hi (a : Fin N) : Integrable (fun η : T → Spin N => monomial (L a) Z η *
        ⟪(η x).val,(η y).val⟫_ℝ ^ k * Real.exp (G η)) (spinProduct N T) :=
      integrable (((continuous_monomial (L a) Z).mul ((continuous_pair x y).pow k)).mul hG.rexp)
    simp_rw [he]
    rw [integral_finsetSum _ fun a _ => hi a]
    exact Finset.sum_nonneg fun a _ => ih (L a) Z

variable [AddCommGroup T]

/-- The double pairing of the ends of one bond against its square. -/
theorem bond_lower {β : ℝ} (hβ : 0 ≤ β) (p : Site →+ T) (i j : Fin N) (x : T) :
    let y := x + p (Pi.single 0 1)
    β ^ 2 / 2 * Real.exp (-β) *
      (∫ η, monomial ![i,j,i,j,i,j,i,j] ![x,x,y,y,x,x,y,y] η * torusWeight β p η
        ∂spinProduct N T) ≤
      ∫ η, monomial ![i,j,i,j] ![x,x,y,y] η * torusWeight β p η ∂spinProduct N T := by
  classical
  intro y
  let u (e : T × Fin 3) := e.1
  let v (e : T × Fin 3) := e.1 + p (Pi.single e.2 1)
  let J (e : T × Fin 3) := if e = (x,0) then 0 else β
  have hJ (e) : 0 ≤ J e := by unfold J; split_ifs <;> [exact le_rfl; exact hβ]
  let G (η : T → Spin N) := ∑ e, J e * ⟪(η (u e)).val,(η (v e)).val⟫_ℝ
  have hG : Continuous G := continuous_finsetSum _ fun e _ => (continuous_pair _ _).const_mul _
  let s (η : T → Spin N) := ⟪(η x).val,(η y).val⟫_ℝ
  have hs : Continuous s := continuous_pair x y
  let m (η : T → Spin N) := monomial ![i,j,i,j] ![x,x,y,y] η
  have hm : Continuous m := continuous_monomial _ _
  let w (η : T → Spin N) := monomial ![i,j,i,j,i,j,i,j] ![x,x,y,y,x,x,y,y] η
  have hw : Continuous w := continuous_monomial _ _
  have hwm (η) : w η = m η ^ 2 := by
    rw [show w η = _ from eight _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ η,show m η = _ from four _ _ _ _ _ _ _ _ η]
    ring
  have hE (η : T → Spin N) : torusWeight β p η = Real.exp (β * s η) * Real.exp (G η) := by
    rw [torusWeight,← Real.exp_add]
    congr 1
    have he (e : T × Fin 3) : β * ⟪(η (u e)).val,(η (v e)).val⟫_ℝ =
        (if e = (x,0) then β * ⟪(η (u e)).val,(η (v e)).val⟫_ℝ else 0) +
          J e * ⟪(η (u e)).val,(η (v e)).val⟫_ℝ := by
      unfold J
      split_ifs <;> ring
    have hr : β * torusEnergy p η = ∑ e : T × Fin 3, β * ⟪(η (u e)).val,(η (v e)).val⟫_ℝ := by
      rw [torusEnergy,Finset.mul_sum,Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun t _ => Finset.mul_sum _ _ _
    rw [hr,Finset.sum_congr rfl fun e _ => he e,Finset.sum_add_distrib,Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ _)]
  have hsum : HasSum (fun k : ℕ => β ^ k / k.factorial *
      ∫ η, m η * s η ^ k * Real.exp (G η) ∂spinProduct N T)
      (∫ η, m η * torusWeight β p η ∂spinProduct N T) := by
    have hc := LeeYang.hasSum_exp_integral (spinProduct N T)
      (W := fun η => ((m η * Real.exp (G η) : ℝ) : ℂ)) (V := fun η => (s η : ℂ))
      (Complex.continuous_ofReal.comp (hm.mul hG.rexp)) (Complex.continuous_ofReal.comp hs) β
    refine Complex.hasSum_ofReal.mp ?_
    convert hc using 1
    · funext k
      rw [Complex.ofReal_mul,← integral_complex_ofReal]
      congr 2
      funext η
      push_cast
      ring
    · rw [← integral_complex_ofReal]
      congr 1
      funext η
      rw [hE]
      push_cast
      ring
  have hterm := le_hasSum hsum 2 fun k _ => mul_nonneg (by positivity)
    (power_nonneg u v J hJ hG (fun _ => rfl) x y k _ _)
  let L (a : Fin N × Fin N) : Fin 8 → Fin N := ![a.1,a.1,a.2,a.2,i,j,i,j]
  let Z : Fin 8 → T := ![x,y,x,y,x,x,y,y]
  have hexp (η) : m η * s η ^ 2 * Real.exp (G η) =
      ∑ a, monomial (L a) Z η * Real.exp (G η) := by
    rw [← Finset.sum_mul]
    congr 1
    have h2 : s η ^ 2 = ∑ a, ∑ b, (η x).val a * (η y).val a * ((η x).val b * (η y).val b) := by
      rw [sq,show s η = _ from inner_expand (η x) (η y),Finset.sum_mul_sum]
    rw [h2,Finset.mul_sum,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [show m η = _ from four _ _ _ _ _ _ _ _ η,
      show monomial (L (a,b)) Z η = _ from eight _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ η]
    ring
  have hij (η) : monomial (L (i,j)) Z η = w η := by
    rw [show w η = _ from eight _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ η,
      show monomial (L (i,j)) Z η = _ from eight _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ η]
    ring
  have hsq : (∫ η, w η * Real.exp (G η) ∂spinProduct N T) ≤
      ∫ η, m η * s η ^ 2 * Real.exp (G η) ∂spinProduct N T := by
    have hi (a : Fin N × Fin N) : Integrable (fun η => monomial (L a) Z η * Real.exp (G η))
        (spinProduct N T) := integrable ((continuous_monomial (L a) Z).mul hG.rexp)
    simp_rw [hexp]
    rw [integral_finsetSum _ fun a _ => hi a]
    have h1 := Finset.single_le_sum (f := fun a =>
      ∫ η, monomial (L a) Z η * Real.exp (G η) ∂spinProduct N T)
      (fun a _ => integral_monomial_exp_nonneg u v J hJ hG (fun _ => rfl) (L a) Z)
      (Finset.mem_univ (i,j))
    simpa only [hij] using h1
  have hlast : Real.exp (-β) * (∫ η, w η * torusWeight β p η ∂spinProduct N T) ≤
      ∫ η, w η * Real.exp (G η) ∂spinProduct N T := by
    rw [← integral_const_mul]
    refine integral_mono (integrable ((hw.mul (continuous_torusWeight N β p)).const_mul _))
      (integrable (hw.mul hG.rexp)) fun η => ?_
    have h1 : s η ≤ 1 := (real_inner_le_norm _ _).trans_eq (by simp)
    have h2 : Real.exp (-β) * Real.exp (β * s η) ≤ 1 := by
      rw [← Real.exp_add]
      exact Real.exp_le_one_iff.mpr (by nlinarith only [mul_le_mul_of_nonneg_left h1 hβ])
    have h3 : 0 ≤ w η * Real.exp (G η) := by rw [hwm]; positivity
    dsimp only
    rw [hE]
    calc
      _ = Real.exp (-β) * Real.exp (β * s η) * (w η * Real.exp (G η)) := by ring
      _ ≤ _ := mul_le_of_le_one_left h3 h2
  have hb : 0 ≤ β ^ 2 / 2 := by positivity
  rw [Nat.factorial_two,Nat.cast_ofNat] at hterm
  change β ^ 2 / 2 * Real.exp (-β) * (∫ η, w η * torusWeight β p η ∂spinProduct N T) ≤ _
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hlast.trans hsq) hb).trans hterm

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Axis
