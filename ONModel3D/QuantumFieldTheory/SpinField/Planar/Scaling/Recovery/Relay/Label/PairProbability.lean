module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.Pair

/-! A finite probability vector stays normalized under both
conditional box averages. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label

open MeasureTheory Finset

variable {Ω I J T : Type} {A B D : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {u : Ω → I} {v : Ω → J}
    [Fintype T] {W : T → Ω × (Ω × Ω) → ℝ}

theorem secondAverage_sum (hW : ∀ i, Measurable (W i)) (hb : ∀ i q, |W i q| ≤ 1)
    (a : T → ℝ) (k : I) (l : J) (z : Ω) :
    secondAverage μ u v (fun q => ∑ i, a i * W i q) k l z =
      ∑ i, a i * secondAverage μ u v (W i) k l z := by
  have hx (i : T) (y : Ω) : Integrable (fun x => W i (x,(y,z))) (cellMeasure μ u k) :=
    integrable_bound ((hW i).comp (measurable_id.prodMk measurable_const))
      (.of_forall fun x => hb i (x,(y,z)))
  have hInner (y : Ω) :
      (∫ x, ∑ i, a i * W i (x,(y,z)) ∂cellMeasure μ u k) =
        ∑ i, a i * firstAverage μ u (W i) k y z := by
    rw [integral_finsetSum (f := fun i x => a i * W i (x,(y,z))) _
      fun i _ => (hx i y).const_mul _]
    simp only [firstAverage,integral_const_mul]
  have hy (i : T) : Integrable (fun y => firstAverage μ u (W i) k y z)
      (cellMeasure μ v l) := by
    have hmi : Measurable (fun q : Ω × Ω => firstAverage μ u (W i) k q.1 q.2) :=
      measurable_cellIntegral (μ := μ) (u := u) (Ξ := Ω × Ω) le_rfl (hW i) k
    exact integrable_bound (hmi.comp (measurable_id.prodMk measurable_const))
      (.of_forall fun y => cellIntegral_bound (fun x => hb i (x,(y,z))) k)
  unfold secondAverage
  simp_rw [show firstAverage μ u (fun q => ∑ i, a i * W i q) k =
    fun y z => ∫ x, ∑ i, a i * W i (x,(y,z)) ∂cellMeasure μ u k from rfl,hInner]
  rw [integral_finsetSum (f := fun i y => a i * firstAverage μ u (W i) k y z) _
    fun i _ => (hy i).const_mul _]
  simp only [integral_const_mul]

theorem secondAverage_prob (hW : ∀ i, Measurable[A.prod (B.prod D)] (W i))
    (hA : A ≤ m) (hB : B ≤ m) (hD : D ≤ m)
    (hn : ∀ i q, 0 ≤ W i q) (hs : ∀ q, ∑ i, W i q = 1) (k : I) (l : J) (z : Ω) :
    (∀ i, 0 ≤ secondAverage μ u v (W i) k l z) ∧
      ∑ i, secondAverage μ u v (W i) k l z = 1 := by
  have hw (i : T) : Measurable (W i) :=
    (hW i).mono (MeasurableSpace.prod_mono hA (MeasurableSpace.prod_mono hB hD)) le_rfl
  have hb (i : T) (q : Ω × (Ω × Ω)) : |W i q| ≤ 1 := by
    rw [abs_of_nonneg (hn i q),← hs q]
    exact single_le_sum (fun j _ => hn j q) (mem_univ i)
  refine ⟨fun i => integral_nonneg (fun y => integral_nonneg (fun x => hn i (x,(y,z)))),?_⟩
  have he := secondAverage_sum (μ := μ) (u := u) (v := v) hw hb (fun _ => 1) k l z
  simp only [one_mul,hs,secondAverage,firstAverage,integral_const,probReal_univ,one_smul] at he
  exact he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label
end
