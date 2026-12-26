module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Identity
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal.Definition

/-! The degree of a character under a common rotation of any chosen coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word

open PhaseDiagram

variable {V E : Type} {D : V → ℝ} {p q : XY.Charge V} {n m : ℝ}

def Degree (D : V → ℝ) (p : XY.Charge V) (n : ℝ) : Prop :=
  ∀ t : ℝ, p (fun i => Circle.exp (D i * t)) = Circle.exp (n * t)

theorem Degree.one (D : V → ℝ) : Degree D 1 0 := by
  intro t
  rw [zero_mul, Circle.exp_zero]
  rfl

theorem Degree.evaluation (D : V → ℝ) (i : V) : Degree D (XY.evaluation i) (D i) :=
  fun _ => rfl

theorem Degree.mul (hp : Degree D p n) (hq : Degree D q m) : Degree D (p * q) (n + m) := by
  intro t
  rw [add_mul, Circle.exp_add, ← hp, ← hq]
  rfl

theorem Degree.div (hp : Degree D p n) (hq : Degree D q m) : Degree D (p / q) (n - m) := by
  intro t
  rw [sub_mul, Circle.exp_sub, ← hp, ← hq]
  rfl

theorem Degree.inv (hp : Degree D p n) : Degree D p⁻¹ (-n) := by
  simpa only [one_div, zero_sub] using (Degree.one D).div hp

theorem Degree.pow (hp : Degree D p n) (k : ℕ) : Degree D (p ^ k) (k * n) := by
  intro t
  rw [ContinuousMonoidHom.pow_apply, hp, mul_assoc, Circle.exp_natCast_mul]

theorem Degree.zpow (hp : Degree D p n) (k : ℤ) : Degree D (p ^ k) (k * n) := by
  intro t
  let f : XY.Charge V →* Circle :=
    ⟨⟨fun r => r (fun i => Circle.exp (D i * t)), rfl⟩, fun _ _ => rfl⟩
  change f (p ^ k) = _
  have hf : f p = Circle.exp (n * t) := hp t
  rw [map_zpow, hf, ← Circle.exp_zsmul, zsmul_eq_mul, mul_assoc]

theorem Degree.prod {χ : E → XY.Charge V} {a : E → ℝ}
    (s : Finset E) (hχ : ∀ e ∈ s, Degree D (χ e) (a e)) :
    Degree D (∏ e ∈ s, χ e) (∑ e ∈ s, a e) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact Degree.one D
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (hχ i (Finset.mem_insert_self _ _)).mul (ih fun j hj =>
      hχ j (Finset.mem_insert_of_mem hj))

theorem Degree.phase [Fintype V] (D : V → ℝ) (r : V → ℤ) :
    Degree D (Large.Diagonal.phase r) (∑ i, (r i : ℝ) * D i) :=
  Degree.prod Finset.univ fun i _ => (Degree.evaluation D i).zpow (r i)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
