module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound.Point

/-!
# One wide local insertion with arbitrary spins

The observable may depend on a cube of growing radius. Outside a fixed
multiple of that radius it behaves as a current: only a two-power
prediction bound at larger radii is used. The spins may collide.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Stress.Fixed Stress.Fixed.Construction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ γ : ℝ}

/-- The constant is independent of the observable, its radius and its
amplitude, and of all the positions. -/
theorem insertion_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist)
    (hγ : Δ < γ) (hγ' : γ < 3 / 2) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a : Spacing in atBot, ∀ (X : Observable) (k : ℕ) (B : ℝ),
      IsBoundedObservable X → DependsOn X (box k : Set Site) → 1 ≤ k → 0 ≤ B →
      (∀ q : ℕ, k ≤ q → (q : ℝ) ^ 2 * prediction X q ≤ B) →
      ∀ (l : Fin n → Fin 2) (p : Fin (n + 1) → Site) (r : Fin (n + 1) → ℝ),
        (∀ i, 0 ≤ r i) → (∀ i, r i ≤ 1) →
        (∀ i j, i ≠ j → r i ≤ a.val * dist (p i) (p j)) → 80 * a.val * k ≤ r 0 →
        |a.val⁻¹ ^ 2 * ∫ σ, X (QFTInfra.Lattice.MaximalCorrelation.translate (p 0) σ) *
            ∏ i, ((z a).val * (σ (p i.succ)).val (l i)) ∂ν.toMeasure| ≤
          C * B * ∏ i, (a.val + r i) ^ (-(Fin.cons 2 fun _ => γ : Fin (n + 1) → ℝ) i) := by
  have hγ₀ : 0 ≤ γ := by linarith only [h.lower, hγ]
  obtain ⟨C, hC, hc⟩ := word_bound hν ht
  obtain ⟨A, hA, ha⟩ := spin_point hν hS h ht hγ hγ'
  refine ⟨C ^ (n + 1) * (160 ^ (2 : ℝ) * (A * 160 ^ γ) ^ n), by positivity, ?_⟩
  filter_upwards [ha] with a ha' X k B hX hs hk hB hp l p r hr hr' hd hr₀
  have hw := hc (m := n + 1) (x := p)
    (X := Fin.cons ((a.val⁻¹ ^ 2) • X) fun i => base z a (.inl (l i)))
    (k := Fin.cons k fun _ => 1) (α := Fin.cons 2 fun _ => γ) (A := Fin.cons B fun _ => A)
    (r := r) (a := a)
    (Fin.cases (hX.smul _) fun i => base_bounded z a (.inl (l i)))
    (Fin.cases (fun σ τ he => congrArg (a.val⁻¹ ^ 2 * ·) (hs he)) fun i =>
      base_support z a (.inl (l i)))
    (Fin.cases zero_le_two fun _ => hγ₀) (Fin.cases hB fun _ => hA.le)
    (Fin.cases hk fun _ => le_rfl) hr hr' hd
    (Fin.cases (fun q hq _ => scaled_prediction a (hk.trans hq) (hp q hq))
      fun i => (ha' (l i)).1)
    (Fin.cases (.inl hr₀) fun i => .inr ⟨rfl, (ha' (l i)).2⟩)
  have he : Transfer.productWord ν
      (Fin.cons ((a.val⁻¹ ^ 2) • X) fun i => base z a (.inl (l i))) p =
      a.val⁻¹ ^ 2 * ∫ σ, X (QFTInfra.Lattice.MaximalCorrelation.translate (p 0) σ) *
        ∏ i, ((z a).val * (σ (p i.succ)).val (l i)) ∂ν.toMeasure := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.smul_apply, smul_eq_mul,
      base, QFTInfra.LatticeMaximalCorrelation.translate, add_zero, mul_assoc]
    rfl
  rw [he] at hw
  refine hw.trans_eq ?_
  rw [Finset.prod_mul_distrib, Fin.prod_univ_succ (n := n)
    (f := fun i => (Fin.cons B fun _ => A : Fin (n + 1) → ℝ) i *
      160 ^ (Fin.cons 2 fun _ => γ : Fin (n + 1) → ℝ) i)]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.prod_const]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound
end
