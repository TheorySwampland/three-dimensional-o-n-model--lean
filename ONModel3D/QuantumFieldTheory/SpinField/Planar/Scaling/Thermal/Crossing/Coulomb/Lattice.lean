module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Coulomb.Ginibre
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Coulomb.Gram

/-! Upper and lower bounds on a separated four-point function.
All six pairs and the quartet are read on one sequence, allowing the
temperature and the positive unit to change at every index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Coulomb

open Critical Critical.Interaction NonGaussian Filter QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram
open scoped Topology

def Readings (K : Kernel 2) : Prop :=
  ∃ (β z : ℕ → ℝ) (t : ℕ → Point 2 → Site), (∀ i, 0 ≤ β i) ∧
    ∀ n (x : Config 2 n), Function.Injective x →
      Tendsto (fun i => z i ^ n * spinMoment (XY.freeState (β i)) (fun _ => 0) (t i ∘ x))
        atTop (𝓝 (K n (fun _ => 0) x))

structure Bounds (m a b c : ℝ) : Prop where
  first : a ≤ m
  second : b ≤ m
  third : c ≤ m
  upper : m ≤ a + b + c

private def leg (β : ℝ) (x y : Site) :=
  spinMoment (XY.freeState β) (fun _ : Fin 2 => 0) ![x,y]

private theorem site_bounds {β : ℝ} (hb : 0 ≤ β) (x : Fin 4 → Site) :
    Bounds (spinMoment (XY.freeState β) (fun _ => 0) x)
      (leg β (x 0) (x 1) * leg β (x 2) (x 3))
      (leg β (x 0) (x 2) * leg β (x 1) (x 3))
      (leg β (x 0) (x 3) * leg β (x 1) (x 2)) := by
  constructor
  · have he : ![x 0,x 1,x 2,x 3] = x := by funext i; fin_cases i <;> rfl
    exact (pair_lower hb _ _ _ _).trans_eq (congrArg (spinMoment _ _) he)
  · refine (pair_lower hb _ _ _ _).trans_eq ?_
    apply MeasureTheory.integral_congr_ae
    exact Eventually.of_forall fun σ => by simp only [Fin.prod_univ_four]; ring!
  · refine (pair_lower hb _ _ _ _).trans_eq ?_
    apply MeasureTheory.integral_congr_ae
    exact Eventually.of_forall fun σ => by simp only [Fin.prod_univ_four]; ring!
  · simpa [leg,spinMoment,Fin.prod_univ_two,Fin.prod_univ_four] using!
      (Bridge.freeState_four_le hb 0 (x 0) (x 1) (x 2) (x 3))

private theorem scale_bounds {m a b c : ℝ} (h : Bounds m a b c) (r : ℝ) :
    Bounds (r^4 * m) (r^4 * a) (r^4 * b) (r^4 * c) := by
  have hp : 0 ≤ r ^ 4 := by positivity
  exact ⟨mul_le_mul_of_nonneg_left h.first hp,mul_le_mul_of_nonneg_left h.second hp,
    mul_le_mul_of_nonneg_left h.third hp,by
      simpa only [mul_add] using mul_le_mul_of_nonneg_left h.upper hp⟩

private theorem limits {m a b c : ℕ → ℝ} {M A B C : ℝ}
    (hm : Tendsto m atTop (𝓝 M)) (ha : Tendsto a atTop (𝓝 A))
    (hb : Tendsto b atTop (𝓝 B)) (hc : Tendsto c atTop (𝓝 C))
    (h : ∀ i, Bounds (m i) (a i) (b i) (c i)) : Bounds M A B C :=
  ⟨le_of_tendsto_of_tendsto' ha hm fun i => (h i).first,
   le_of_tendsto_of_tendsto' hb hm fun i => (h i).second,
   le_of_tendsto_of_tendsto' hc hm fun i => (h i).third,
   le_of_tendsto_of_tendsto' hm ((ha.add hb).add hc) fun i => (h i).upper⟩

def cost (K : Kernel 2) (x : Config 2 4) (i j k : Fin 4) :=
  pair K (x 0) (x i) * pair K (x j) (x k)

def loss (K : Kernel 2) (x : Config 2 4) :=
  cost K x 1 2 3 + cost K x 2 1 3 + cost K x 3 1 2 - four K x

theorem Readings.bounds {K : Kernel 2} (h : Readings K) {x : Config 2 4}
    (hx : Function.Injective x) :
    Bounds (four K x) (cost K x 1 2 3) (cost K x 2 1 3) (cost K x 3 1 2) := by
  obtain ⟨β,z,t,hb,ht⟩ := h
  have hp (i j : Fin 4) (hij : i ≠ j) :
      Tendsto (fun k => z k ^ 2 * leg (β k) (t k (x i)) (t k (x j)))
        atTop (𝓝 (pair K (x i) (x j))) := by
    have hl := ht 2 ![x i,x j] (Matrix.injective_pair_iff_ne.mpr (hx.ne hij))
    have he : (![0,0] : Fin 2 → Fin 2) = fun _ => 0 := by funext k; fin_cases k <;> rfl
    unfold pair
    erw [he]
    refine hl.congr fun k => ?_
    have hd : t k ∘ ![x i,x j] = ![t k (x i),t k (x j)] := by
      funext a; fin_cases a <;> rfl
    rw [hd]
    rfl
  have hu (i j k : Fin 4) (hi : 0 ≠ i) (hj : j ≠ k) :
      Tendsto (fun m => z m ^ 4 *
        (leg (β m) (t m (x 0)) (t m (x i)) * leg (β m) (t m (x j)) (t m (x k))))
        atTop (𝓝 (cost K x i j k)) :=
    ((hp 0 i hi).mul (hp j k hj)).congr fun m => by ring
  exact limits (ht 4 x hx) (hu 1 2 3 (by decide) (by decide))
    (hu 2 1 3 (by decide) (by decide)) (hu 3 1 2 (by decide) (by decide))
    fun m => scale_bounds (site_bounds (hb m) (t m ∘ x)) (z m)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Coulomb
end
