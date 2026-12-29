module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Compact.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Bounds
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Compact.Matched
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Chart.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Transfer.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis

/-!
# Uniform charts and replacement of insertions

A product of tame insertions has uniform holomorphic charts at distinct
points, so all its differences are bounded there. If one of the
insertions is negligible the whole product vanishes, with all its
differences. Hence every slot can be replaced independently by another
one with a negligible error.
-/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Compact

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Stress (position)
open Stress.Fixed Stress.Fixed.Construction
open Stress.Multiple.Expansion.Compact (differences_add)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {a : ℕ → Spacing} {n : ℕ}
    {X Y : ℕ → Fin n → Observable} {i : Fin n}

/-- The same charts control all differences of the product. -/
theorem charts (hν : IsFreeBoundaryState betaChi ν) (ha : Vanishing a)
    (hX : ∀ i, Tame a (fun k => X k i)) :
    Difference.HasCharts a (fun k => Transfer.productWord ν (X k)) := by
  choose r hr hs using fun i => (hX i).support
  have hb : Transfer.SquareBound ν a X := by
    refine Transfer.squareBound_of_wall hν (wall_of_twist hν Current.bounded_twist) ha
      (fun k i => (hX i).bounded k)
      (fun hρ hp => eventually_all.mpr fun i => (hX i).supported hρ hp) ?_
    intro ρ p hρ hp i
    obtain ⟨E, hE⟩ := (hX i).prediction ρ p hρ hp
    exact ⟨|E| + 1, by positivity,
      hE.mono fun k hk => hk.trans (by linarith only [le_abs_self E])⟩
  refine (hb.cutFamily (NonGaussian.Threshold.reflected hν).1 ha (fun k i => (hX i).bounded k)
    (r := fun k => ∑ i, r i k) ?_ (fun k i => dependsOn_box_mono
      (Finset.single_le_sum (f := fun j => r j k) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)) (hs i k))).hasCharts ha
  have h := tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun i _ => hr i
  simpa only [Finset.sum_const_zero, Nat.cast_sum, Finset.mul_sum] using h

/-- One negligible insertion suffices, for all moving centers. -/
theorem Negligible.word (hν : IsFreeBoundaryState betaChi ν) (ha : Vanishing a)
    (hX : ∀ i, Tame a (fun k => X k i)) (hi : Negligible a (fun k => X k i))
    {x : ℕ → Fin n → Site} {y : Config 2 n} (hy : Function.Injective y)
    (hx : Tendsto (fun k => position (a k) ∘ x k) atTop (𝓝 y)) :
    Tendsto (fun k => Transfer.productWord ν (X k) (x k)) atTop (𝓝 0) := by
  obtain ⟨ρ, hρ, p, C, hC, hp, hb⟩ :=
    boxComparison hν (wall_of_twist hν Current.bounded_twist) ha n x y hy hx
  choose E hE using fun j => (hX j).prediction ρ p hρ hp
  have hz := ((hi.vanish ρ p hρ hp).mul_const (∏ j ∈ Finset.univ.erase i, E j)).const_mul C
  rw [zero_mul, mul_zero] at hz
  refine squeeze_zero_norm' ?_ hz
  filter_upwards [hb, eventually_all.mpr fun j => (hX j).supported hρ hp,
    eventually_all.mpr hE] with k hk h₁ h₂
  rw [Real.norm_eq_abs]
  refine (hk (X k) (fun j => (hX j).bounded k) h₁).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => prediction_nonneg _ _)
    fun j _ => h₂ j) (prediction_nonneg _ _)

theorem derivatives_zero (I : List (Fin n × Fin 3)) :
    derivatives I (0 : Config 2 n → ℝ) = 0 := by
  induction I with
  | nil => rfl
  | cons p I ih =>
    funext x
    change fderiv ℝ (derivatives I 0) x _ = 0
    rw [ih]
    simp

/-- All position differences vanish together with the value. -/
theorem Negligible.converges (hν : IsFreeBoundaryState betaChi ν) (ha : Vanishing a)
    (hX : ∀ i, Tame a (fun k => X k i)) (hi : ∃ i, Negligible a (fun k => X k i))
    (I : List (Fin n × Fin 3)) :
    Difference.Converges a (fun k => Transfer.productWord ν (X k)) I 1 0 := by
  obtain ⟨i, hi⟩ := hi
  rw [← derivatives_zero I]
  refine Difference.Converges.all (fun x y hy hx => ?_) ha contDiffOn_const
    (fun p J => (charts hν ha hX).locallyBounded ha _) I
  change Tendsto _ _ (𝓝 (1 * (0 : ℝ)))
  rw [mul_zero]
  exact hi.word hν ha hX hy hx

private theorem word_update_sub (Z : Fin n → Observable) (hZ : ∀ j, IsBoundedObservable (Z j))
    {A B : Observable} (hA : IsBoundedObservable A) (hB : IsBoundedObservable B) (i : Fin n)
    (x : Fin n → Site) : Transfer.productWord ν (Function.update Z i (A - B)) x =
      Transfer.productWord ν (Function.update Z i A) x -
        Transfer.productWord ν (Function.update Z i B) x := by
  have he (W : Observable) (σ : SpinConfiguration 2) :
      ∏ j, Function.update Z i W j (QFTInfra.LatticeMaximalCorrelation.translate (x j) σ) =
        W (QFTInfra.LatticeMaximalCorrelation.translate (x i) σ) *
          ∏ j ∈ Finset.univ.erase i,
            Z j (QFTInfra.LatticeMaximalCorrelation.translate (x j) σ) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have hb (W : Observable) (hW : IsBoundedObservable W) :
      Integrable (fun σ => ∏ j, Function.update Z i W j
        (QFTInfra.LatticeMaximalCorrelation.translate (x j) σ)) ν.toMeasure := by
    refine (IsBoundedObservable.prod (fun j σ => Function.update Z i W j
      (QFTInfra.LatticeMaximalCorrelation.translate (x j) σ))
      fun j => IsBoundedObservable.translate ?_ _).integrable _
    by_cases hj : j = i
    · rw [hj, Function.update_self]
      exact hW
    · rw [Function.update_of_ne hj]
      exact hZ j
  simp only [Transfer.productWord]
  rw [← integral_sub (hb A hA) (hb B hB)]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [he, Pi.sub_apply, sub_mul]

private def mix (X Y : ℕ → Fin n → Observable) (S : Finset (Fin n)) (k : ℕ) (i : Fin n) :
    Observable := if i ∈ S then X k i else Y k i

private theorem tame_mix (hX : ∀ i, Tame a (fun k => X k i)) (hY : ∀ i, Tame a (fun k => Y k i))
    (S : Finset (Fin n)) (i : Fin n) : Tame a (fun k => mix X Y S k i) := by
  by_cases h : i ∈ S
  · simpa only [mix, h, ite_true] using hX i
  · simpa only [mix, h, ite_false] using hY i

private theorem mix_univ (k : ℕ) : mix X Y Finset.univ k = X k := by
  funext i
  simp [mix]

private theorem mix_empty (k : ℕ) : mix X Y ∅ k = Y k := by
  funext i
  simp [mix]

/-- Independent replacement of all insertions, for all differences and
without any assumption on the limits of the two products. -/
theorem replace (hν : IsFreeBoundaryState betaChi ν) (ha : Vanishing a)
    (hX : ∀ i, Tame a (fun k => X k i)) (hY : ∀ i, Tame a (fun k => Y k i))
    (hd : ∀ i, Negligible a (fun k => X k i - Y k i)) (I : List (Fin n × Fin 3)) :
    Difference.Converges a (fun k x =>
      Transfer.productWord ν (X k) x - Transfer.productWord ν (Y k) x) I 1 0 := by
  suffices h : ∀ S : Finset (Fin n), Difference.Converges a (fun k x =>
      Transfer.productWord ν (mix X Y S k) x - Transfer.productWord ν (Y k) x) I 1 0 by
    simpa only [mix_univ] using h Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro x y _ _
    simp only [mix_empty, sub_self]
    change Tendsto _ _ (𝓝 (1 * (0 : ℝ)))
    rw [mul_zero]
    have h (k : ℕ) : differences (a k) I (fun _ => 0) (x k) = 0 := by
      have h := differences_add (a k) I (fun _ => 0) (fun _ => 0) (x k)
      simp only [add_zero] at h
      linarith only [h]
    simp only [h]
    exact tendsto_const_nhds
  | insert i S hi ih =>
    let Z := fun k => Function.update (mix X Y S k) i (X k i - Y k i)
    have hZ (j : Fin n) : Tame a (fun k => Z k j) := by
      by_cases hj : j = i
      · subst j
        simpa only [Z, Function.update_self] using (hd i).toTame
      · simpa only [Z, Function.update_of_ne hj] using tame_mix hX hY S j
    have hz := Negligible.converges hν ha hZ ⟨i, by simpa only [Z, Function.update_self] using hd i⟩ I
    have he (k : ℕ) (x : Fin n → Site) : Transfer.productWord ν (mix X Y (insert i S) k) x -
        Transfer.productWord ν (Y k) x = Transfer.productWord ν (Z k) x +
          (Transfer.productWord ν (mix X Y S k) x - Transfer.productWord ν (Y k) x) := by
      have h₁ : Function.update (mix X Y S k) i (X k i) = mix X Y (insert i S) k := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [mix]
        · simp [mix, hj]
      have h₂ : Function.update (mix X Y S k) i (Y k i) = mix X Y S k := by
        refine Function.update_eq_self_iff.mpr ?_
        simp [mix, hi]
      rw [word_update_sub _ (fun j => (tame_mix hX hY S j).bounded k) ((hX i).bounded k)
        ((hY i).bounded k), h₁, h₂]
      ring
    intro x y hy hx
    simp only [he, differences_add]
    have ht := (hz x y hy hx).add (ih x y hy hx)
    change Tendsto _ _ (𝓝 (1 * (0 : ℝ) + 1 * (0 : ℝ))) at ht
    change Tendsto _ _ (𝓝 (1 * (0 : ℝ)))
    rw [mul_zero, add_zero] at ht
    rw [mul_zero]
    exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Compact
end
