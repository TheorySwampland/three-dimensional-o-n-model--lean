module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Bound
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Copy
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Torus
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Recursion

/-! Periodic prisms as cycles of layers. A table which does not depend on time
turns every step of the transfer, for one plane and for 426 orthogonal
planes, continuity/smooth-charge.md, lines 125–139. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge

open MeasureTheory LeeYang PhaseDiagram Filter
open scoped InnerProductSpace ComplexConjugate Topology

variable {N : ℕ+} {β : ℝ}

/-- The other endpoint of a bond in the periodic section. -/
def sectionTarget (M : ℕ) (e : (ZMod M × ZMod M) × Fin 2) : ZMod M × ZMod M :=
  if e.2 = 0 then (e.1.1 + 1, e.1.2) else (e.1.1, e.1.2 + 1)

/-- The interaction inside a periodic section. -/
def sectionPotential (N : ℕ+) (β : ℝ) (M : ℕ) [NeZero M] : C(ZMod M × ZMod M → Spin N, ℝ) :=
  bondPotential N β (fun e : (ZMod M × ZMod M) × Fin 2 => e.1) (sectionTarget M)

/-- A table on the time bonds which does not depend on time. -/
def lateralTable {n M : ℕ} (h : ZMod M × ZMod M → ℝ) (e : (ZMod n × ZMod M × ZMod M) × Fin 3) : ℝ :=
  if e.2 = 0 then h e.1.2 else 0

theorem ring_layer {B : Type*} [Fintype B] (T : B → Turn N) (t : B → ℝ) (V : C(B → Spin N, ℝ))
    (m : ℕ) (s : Fin (m+1+1) → B → Spin N) :
    ring (layerKernel β T t V) (m+1) s = Complex.exp (∑ k, (β * ∑ x, (T x).link (t x : ℂ)
      (s k x).val (s (k+1) x).val + (V (s k) : ℂ))) := by
  have he (k : Fin (m+1+1)) : layerKernel β T t V (s k, s (k+1)) =
      Complex.exp (V (s k) / 2) * Complex.exp (β * ∑ x, (T x).link (t x : ℂ) (s k x).val
        (s (k+1) x).val) * Complex.exp (V (s (k+1)) / 2) := by
    change (Real.exp (V (s k) / 2) : ℂ) * _ * (Real.exp (V (s (k+1)) / 2) : ℂ) = _
    rw [Complex.ofReal_exp, Complex.ofReal_exp]
    push_cast
    rfl
  have hs : ∏ k : Fin (m+1+1), Complex.exp (V (s (k+1)) / 2 : ℂ) =
      ∏ k, Complex.exp (V (s k) / 2 : ℂ) :=
    Equiv.prod_comp (Equiv.addRight (1 : Fin (m+1+1))) fun k => Complex.exp (V (s k) / 2 : ℂ)
  unfold ring
  simp only [he, Finset.prod_mul_distrib]
  rw [hs, Complex.exp_sum, mul_right_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring

theorem action_prism (β : ℝ) (n M : ℕ) [NeZero n] [NeZero M]
    (σ : ZMod n × ZMod M × ZMod M → Spin N) :
    action β (prismMap n M) σ = ∑ k, (β * ∑ x, ⟪(σ (k, x)).val, (σ (k+1, x)).val⟫_ℝ +
      sectionPotential N β M fun x => σ (k, x)) := by
  have h0 : prismMap n M (Pi.single 0 1) = (1, 0, 0) := by simp [prismMap]
  have h1 : prismMap n M (Pi.single 1 1) = (0, 1, 0) := by simp [prismMap]
  have h2 : prismMap n M (Pi.single 2 1) = (0, 0, 1) := by simp [prismMap]
  rw [action, torusEnergy, Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, sectionPotential, bondPotential_apply, ← mul_add, Fintype.sum_prod_type
    (f := fun e : (ZMod M × ZMod M) × Fin 2 => _), ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fin.sum_univ_three, h0, h1, h2, Fin.sum_univ_two, add_assoc]
  have e0 : x + (0, 0) = x := add_zero x
  have e1 : x + (1, 0) = (x.1 + 1, x.2) := by ext <;> simp
  have e2 : x + (0, 1) = (x.1, x.2 + 1) := by ext <;> simp
  simp only [sectionTarget, Prod.mk_add_mk, add_zero, e0, e1, e2, ite_true, one_ne_zero, ite_false]

/-- The integral of a turned prism is the cycle of its layers. -/
theorem integral_prism (hβ : 0 ≤ β) (T : Turn N) (M m : ℕ) [NeZero M] (h : ZMod M × ZMod M → ℝ)
    (Q : (ZMod (m+2) × ZMod M × ZMod M → Spin N) → ℂ)
    (hQ : ∀ σ, Q σ = ∑ k, β * ∑ x, (T.link (h x : ℂ) (σ (k, x)).val (σ (k+1, x)).val -
      (⟪(σ (k, x)).val, (σ (k+1, x)).val⟫_ℝ : ℂ))) :
    (∫ σ, Complex.exp (Q σ) * (Real.exp (action β (prismMap (m+2) M) σ) : ℂ)
      ∂prior (ZMod (m+2) × ZMod M × ZMod M) N) =
      (cycle (prior (ZMod M × ZMod M) N)
        (layerKernel β (fun _ => T) h (sectionPotential N β M)) m : ℂ) := by
  let K := layerKernel β (fun _ : ZMod M × ZMod M => T) h (sectionPotential N β M)
  let F : (ZMod (m+2) → ZMod M × ZMod M → Spin N) → ℂ := ring K (m+1)
  have he (σ : ZMod (m+2) × ZMod M × ZMod M → Spin N) :
      Complex.exp (Q σ) * (Real.exp (action β (prismMap (m+2) M) σ) : ℂ) = F (Function.curry σ) := by
    have hr : F (Function.curry σ) = _ := ring_layer (β := β) (fun _ : ZMod M × ZMod M => T) h
      (sectionPotential N β M) m (Function.curry σ)
    rw [hr, Complex.ofReal_exp, ← Complex.exp_add, hQ, action_prism]
    congr 1
    push_cast
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_sub_distrib, mul_sub]
    change _ = β * ∑ x, T.link (h x : ℂ) (σ (k, x)).val (σ (k+1, x)).val +
      ((sectionPotential N β M fun x => σ (k, x) : ℝ) : ℂ)
    ring
  simp only [he]
  rw [Cylinder.integral_curry (C := ZMod (m+2)) (I := ZMod M × ZMod M) F]
  exact integral_ring (layerKernel_hermitian hβ _ _) (layerKernel_positive hβ _ _) m

theorem partition_prism (hβ : 0 ≤ β) (T : Turn N) (M m : ℕ) [NeZero M] :
    partition (action (N := N) β (prismMap (m+2) M)) = cycle (prior (ZMod M × ZMod M) N)
      (layerKernel β (fun _ => T) 0 (sectionPotential N β M)) m := by
  have h := integral_prism hβ T M m 0 (fun _ => 0) fun σ => by
    refine (Finset.sum_eq_zero fun k _ => ?_).symm
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun x _ => ?_)
    change T.link ((0:ℝ) : ℂ) _ _ - _ = 0
    rw [Complex.ofReal_zero, T.link_zero, sub_self]
  simp only [Complex.exp_zero, one_mul] at h
  rw [integral_complex_ofReal] at h
  exact Complex.ofReal_injective h

/-- Sums which only see the time bonds. -/
theorem sum_time {n M : ℕ} [NeZero n] [NeZero M] {f : (ZMod n × ZMod M × ZMod M) × Fin 3 → ℝ}
    (h : ∀ y k, k ≠ 0 → f (y, k) = 0) : ∑ e, f e = ∑ k, ∑ x, f ((k, x), 0) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => ?_
  rw [Fin.sum_univ_three, h _ 1 (by decide), h _ 2 (by decide), add_zero, add_zero]

/-- One plane turned on the time bonds. -/
theorem twist_time (i j : Fin N) (β : ℝ) (n M : ℕ) [NeZero n] [NeZero M]
    (h : ZMod M × ZMod M → ℝ) (σ : ZMod n × ZMod M × ZMod M → Spin N) :
    twist Prod.fst (target (prismMap n M)) (fun _ => β) i j (lateralTable h) σ =
      ∑ k, β * ∑ x, ((Complex.cosh (h x) - 1) * (contact i j (σ (k, x)) (σ (k+1, x)) : ℂ) +
        Complex.I * Complex.sinh (h x) * (wedge i j (σ (k, x)) (σ (k+1, x)) : ℂ)) := by
  have h0 : prismMap n M (Pi.single 0 1) = (1, 0, 0) := by simp [prismMap]
  have ht (k : ZMod n) (x : ZMod M × ZMod M) : target (prismMap n M) ((k, x), 0) = (k+1, x) := by
    change (k, x) + prismMap n M (Pi.single 0 1) = _
    rw [h0]
    ext <;> simp
  rw [twist, sum_time fun y k hk => by simp [lateralTable, hk],
    sum_time fun y k hk => by simp [lateralTable, hk]]
  simp only [ht, lateralTable, ite_true]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

theorem twist_prism {i j : Fin N} (hij : i ≠ j) (β : ℝ) (n M : ℕ) [NeZero n] [NeZero M]
    (h : ZMod M × ZMod M → ℝ) (σ : ZMod n × ZMod M × ZMod M → Spin N) :
    twist Prod.fst (target (prismMap n M)) (fun _ => β) i j (lateralTable h) σ =
      ∑ k, β * ∑ x, ((plane hij).turn.link (h x : ℂ) (σ (k, x)).val (σ (k+1, x)).val -
        (⟪(σ (k, x)).val, (σ (k+1, x)).val⟫_ℝ : ℂ)) := by
  rw [twist_time]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [plane_link, contact, wedge]
  ring

theorem torusGain_prism (hβ : 0 ≤ β) {i j : Fin N} (hij : i ≠ j) (M m : ℕ) [NeZero M]
    (h : ZMod M × ZMod M → ℝ) :
    torusGain β (prismMap (m+2) M) i j (lateralTable h) =
      Real.log (cycle (prior (ZMod M × ZMod M) N)
        (layerKernel β (fun _ => (plane hij).turn) h (sectionPotential N β M)) m) -
      Real.log (cycle (prior (ZMod M × ZMod M) N)
        (layerKernel β (fun _ => (plane hij).turn) 0 (sectionPotential N β M)) m) := by
  rw [torusGain, gain, ratio, integral_prism hβ (plane hij).turn M m h _
    (twist_prism hij β (m+2) M h), Complex.ofReal_re, partition_prism hβ (plane hij).turn M m]
  exact Real.log_div (cycle_pos hβ _ _ _ m).ne' (cycle_pos hβ _ _ _ m).ne'

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge
end
