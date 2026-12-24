module

public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Stack
public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Pin
public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Copies
public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Ends

/-! With the spins fixed on the cutting planes, the exponent of the periodic prism
under a constant imaginary rotation is the sum of the exponents of the slabs.
The rotation of the edges at the planes becomes the angle of the end legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab

open MeasureTheory PhaseDiagram LeeYang
open LayerBridge.Capacity (exchange)
open FixedCenter (poleSpin poleSpin_apply)
open FixedCenter.Large (contact wedge twist uniform prismMap)
open scoped InnerProductSpace

variable {k n M : ℕ} [NeZero M] [NeZero (k*(n+1))] {N : ℕ+} {i j : Fin N} {β h : ℝ}


/-- The exponent of one edge with the imaginary rotation `t`. -/
def edgeTerm (i j : Fin N) (β t : ℝ) (s s' : Spin N) : ℂ :=
  β * ((⟪s.val, s'.val⟫_ℝ : ℂ) + ((Real.cosh t - 1 : ℝ) : ℂ) * (contact i j s s' : ℂ) +
    Complex.I * (Real.sinh t : ℂ) * (wedge i j s s' : ℂ))

theorem pole_other (hij : i ≠ j) : (poleSpin i).val j = 0 := by
  change (EuclideanSpace.single i (1:ℝ) : SpinSpace N) j = 0
  simp [hij.symm]

theorem edgeTerm_pole_left (hij : i ≠ j) (t : ℝ) (s : Spin N) :
    edgeTerm i j β t (poleSpin i) s = β * ((Real.cosh t : ℂ) * (s.val i : ℂ) +
      Complex.I * (Real.sinh t : ℂ) * (s.val j : ℂ)) := by
  have h : ⟪(poleSpin i).val, s.val⟫_ℝ = s.val i := PhaseDiagram.Length.inner_pole i _
  simp only [edgeTerm, h, contact, wedge, poleSpin_apply, pole_other hij]
  push_cast
  ring

theorem edgeTerm_pole_right (hij : i ≠ j) (t : ℝ) (s : Spin N) :
    edgeTerm i j β t s (poleSpin i) = β * ((Real.cosh t : ℂ) * (s.val i : ℂ) -
      Complex.I * (Real.sinh t : ℂ) * (s.val j : ℂ)) := by
  have h : ⟪s.val, (poleSpin i).val⟫_ℝ = s.val i :=
    (real_inner_comm _ _).trans (PhaseDiagram.Length.inner_pole i _)
  simp only [edgeTerm, h, contact, wedge, poleSpin_apply, pole_other hij]
  push_cast
  ring

/-- The full exponent of the prism. -/
def prismExponent (i j : Fin N) (β h t : ℝ) (L M : ℕ) [NeZero L] [NeZero M]
    (σ : ZMod L × Plate M → Spin N) : ℂ :=
  twist Prod.fst (FixedCenter.Large.target (prismMap L M)) (fun _ => β) i j (fun e => t * uniform e) σ +
    (act i Prod.fst (FixedCenter.Large.target (prismMap L M)) (fun _ => β) (fun _ => h) σ : ℂ)

/-- The contribution of one site. -/
def siteTerm (i j : Fin N) (β h t : ℝ) (L M : ℕ) (σ : ZMod L × Plate M → Spin N)
    (x : ZMod L × Plate M) : ℂ :=
  edgeTerm i j β t (σ x) (σ (x.1+1,x.2)) + (β * ⟪(σ x).val, (σ (x.1,x.2+lateral 1)).val⟫_ℝ +
    β * ⟪(σ x).val, (σ (x.1,x.2+lateral 2)).val⟫_ℝ + h * (σ x).val i : ℝ)

omit [NeZero (k*(n+1))] in
theorem prismExponent_eq (t : ℝ) (L : ℕ) [NeZero L] (σ : ZMod L × Plate M → Spin N) :
    prismExponent i j β h t L M σ = ∑ x, siteTerm i j β h t L M σ x := by
  have h1 (x : ZMod L × Plate M) : FixedCenter.Large.target (prismMap L M) (x,0) = (x.1+1,x.2) :=
    target_time x.1 x.2
  have h2 (x : ZMod L × Plate M) (d : Fin 3) (hd : d ≠ 0) :
      FixedCenter.Large.target (prismMap L M) (x,d) = (x.1,x.2+lateral d) := target_lateral x.1 x.2 hd
  simp only [prismExponent, twist, act, exchange, projection, Fintype.sum_prod_type (α₂ := Fin 3),
    Fin.sum_univ_three, h1, h2 _ 1 (by decide), h2 _ 2 (by decide), uniform, ite_true,
    one_ne_zero, show (2 : Fin 3) ≠ 0 by decide, ite_false, mul_zero, mul_one, Real.cosh_zero,
    Real.sinh_zero, sub_self, zero_mul, add_zero, siteTerm, edgeTerm]
  push_cast
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- The exponent of a slab with the linear angle, written by sites. -/
theorem slab_exponent (hn : 1 ≤ n) (hij : i ≠ j) (t : ℝ) (η : Layers n M → Spin N) :
    gaugeAction i j Prod.fst head (bond β) Prod.snd (endStrength height n β h)
        (endAngle height n) (fun x => (height x : ℝ)) 0 (t * Complex.I) η =
      ∑ x : Layers n M, ((if x.1.val + 1 < n then edgeTerm i j β t (η x) (η (next x.1,x.2)) else
          edgeTerm i j β t (η x) (poleSpin i)) +
        (β * ⟪(η x).val, (η (x.1,x.2+lateral 1)).val⟫_ℝ +
          β * ⟪(η x).val, (η (x.1,x.2+lateral 2)).val⟫_ℝ + h * (η x).val i : ℝ)) +
      ∑ y : Plate M, edgeTerm i j β t (poleSpin i) (η (⟨0,hn⟩,y)) := by
  have hc (a : ℝ) : Complex.cos (t * Complex.I * (a:ℂ)) = (Real.cosh (t * a) : ℂ) := by
    rw [show (t:ℂ) * Complex.I * (a:ℂ) = ((t * a : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.cos_mul_I, Complex.ofReal_cosh]
  have hs (a : ℝ) : Complex.sin (t * Complex.I * (a:ℂ)) = (Real.sinh (t * a) : ℂ) * Complex.I := by
    rw [show (t:ℂ) * Complex.I * (a:ℂ) = ((t * a : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.sin_mul_I, Complex.ofReal_sinh]
  have hleg : ∑ q : Fin 3 × Layers n M, (endStrength height n β h q : ℂ) *
      (Complex.cos (0 * endAngle height n q + t * Complex.I * (endAngle height n q - height q.2 : ℝ)) *
          ((η q.2).val i : ℂ) -
        Complex.sin (0 * endAngle height n q + t * Complex.I * (endAngle height n q - height q.2 : ℝ)) *
          ((η q.2).val j : ℂ)) =
      ∑ x : Layers n M, ((if x.1.val + 1 < n then 0 else edgeTerm i j β t (η x) (poleSpin i)) +
        (h * (η x).val i : ℝ)) + ∑ y : Plate M, edgeTerm i j β t (poleSpin i) (η (⟨0,hn⟩,y)) := by
    have h0 : ∑ y : Plate M, edgeTerm i j β t (poleSpin i) (η (⟨0,hn⟩,y)) =
        ∑ x : Layers n M, (if x.1 = ⟨0,hn⟩ then edgeTerm i j β t (poleSpin i) (η x) else 0) := by
      rw [Fintype.sum_prod_type_right (α₁ := Fin n) (α₂ := Plate M)]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [h0, ← Finset.sum_add_distrib, Fintype.sum_prod_type_right (α₁ := Fin 3)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fin.sum_univ_three]
    have hx := x.1.isLt
    have e0 : (endStrength height n β h (0,x)) = if x.1 = ⟨0,hn⟩ then β else 0 := by
      simp only [endStrength, ite_true, edgeField, height, Fin.ext_iff]
      exact if_congr (by omega) rfl rfl
    have e1 : (endStrength height n β h (1,x)) = h := by simp [endStrength]
    have e2 : (endStrength height n β h (2,x)) = if x.1.val + 1 < n then 0 else β := by
      simp only [endStrength, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
        ite_false, edgeField, height]
      by_cases h1 : x.1.val + 1 < n
      · rw [ite_eq_left h1]
        exact ite_eq_right (show ¬(n + 1 - (x.1.val + 1) = 1) by omega)
      · rw [ite_eq_right h1]
        exact ite_eq_left (show n + 1 - (x.1.val + 1) = 1 by omega)
    have a0 : endAngle height n (0,x) = 0 := by simp [endAngle]
    have a1 : endAngle height n (1,x) = height x := by simp [endAngle]
    have a2 : endAngle height n (2,x) = n + 1 := by
      simp [endAngle, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
    simp only [zero_mul, zero_add, hc, hs, e0, e1, e2, a0, a1, a2, sub_self, mul_zero,
      one_mul, Complex.ofReal_zero, sub_zero, Complex.cos_zero, Complex.sin_zero]
    by_cases h1 : x.1 = ⟨0,hn⟩
    · have h2 : (height x : ℝ) = 1 := by simp [height, h1]
      by_cases h3 : x.1.val + 1 < n
      · simp only [h1, h2, ite_true, zero_sub, mul_neg, mul_one, Real.cosh_neg, Real.sinh_neg,
          show ((⟨0,hn⟩ : Fin n).val + 1 < n) by rw [h1] at h3; exact h3, edgeTerm_pole_left hij]
        push_cast
        ring
      · have h4 : (n:ℝ) = 1 := by
          have h5 : x.1.val = 0 := congrArg Fin.val h1
          exact_mod_cast (by omega : n = 1)
        simp only [h1, h2, ite_true, zero_sub, mul_neg, mul_one, Real.cosh_neg, Real.sinh_neg,
          show ¬((⟨0,hn⟩ : Fin n).val + 1 < n) by rw [h1] at h3; exact h3, ite_false,
          edgeTerm_pole_left hij, edgeTerm_pole_right hij, h4, add_sub_cancel_right]
        push_cast
        ring
    · by_cases h3 : x.1.val + 1 < n
      · simp only [h1, h3, ite_true, ite_false]
        push_cast
        ring
      · have h4 : ((n:ℝ) + 1 - height x) = 1 := by
          have h5 : height x = n := by
            simp only [height]
            omega
          rw [h5]
          ring
        simp only [h1, h3, ite_false, h4, mul_one, edgeTerm_pole_right hij]
        push_cast
        ring
  rw [gaugeAction, hleg, ← add_assoc]
  refine congrArg₂ (· + ·) ?_ rfl
  simp only [exchange, Complex.ofReal_sum, Fintype.sum_prod_type (α₂ := Fin 3), Fin.sum_univ_three]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have d1 : head (x,(1 : Fin 3)) = (x.1,x.2+lateral 1) := by simp [head]
  have d2 : head (x,(2 : Fin 3)) = (x.1,x.2+lateral 2) := by
    simp [head, show (2 : Fin 3) ≠ 0 by decide]
  have d0 : head (x,(0 : Fin 3)) = (next x.1,x.2) := by simp [head]
  have b1 : bond β (x,(1 : Fin 3)) = β := by simp [bond]
  have b2 : bond β (x,(2 : Fin 3)) = β := by simp [bond, show (2 : Fin 3) ≠ 0 by decide]
  have b0 : bond β (x,(0 : Fin 3)) = if x.1.val + 1 < n then β else 0 := by simp [bond]
  have l1 (d : Fin 3) : (height (x.1,x.2+lateral d) : ℝ) - height x = 0 := sub_self _
  simp only [d1, d2, d0, b1, b2, b0, l1, Complex.ofReal_zero, mul_zero,
    Complex.cos_zero, Complex.sin_zero, sub_self, zero_mul, add_zero]
  by_cases h3 : x.1.val + 1 < n
  · have l0 : (height (next x.1,x.2) : ℝ) - height x = 1 := by
      simp [height, next_val h3]
    simp only [h3, ite_true, l0, hc, hs, mul_one, edgeTerm]
    push_cast
    ring
  · simp only [h3, ite_false]
    push_cast
    ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab
end
