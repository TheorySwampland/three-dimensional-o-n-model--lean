module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.CellMeasure

/-! Two successive marginal redraws preserve the choice of the
first box's letter while averaging the other box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label

open Filter MeasureTheory
open Recovery.Block.Compact (Joint)
open Recovery.Block.Variation (project)

variable {Ω I J : Type} {A B D : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {u : Ω → I} {v : Ω → J}
    {F : Ω × (Ω × Ω) → ℝ} {K H : Ω × Ω → ℝ}

def firstAverage (μ : Measure Ω) (u : Ω → I) (F : Ω × (Ω × Ω) → ℝ)
    (k : I) (y z : Ω) : ℝ :=
  ∫ x, F (x,(y,z)) ∂cellMeasure μ u k

def secondAverage (μ : Measure Ω) (u : Ω → I) (v : Ω → J)
    (F : Ω × (Ω × Ω) → ℝ) (k : I) (l : J) (z : Ω) : ℝ :=
  ∫ y, firstAverage μ u F k y z ∂cellMeasure μ v l

theorem firstAverage_measurable (hA : A ≤ m) (hF : Measurable[A.prod (B.prod D)] F) :
    Measurable[(inferInstance : MeasurableSpace I).prod (B.prod D)]
      (fun p : I × (Ω × Ω) => firstAverage (m := m) μ u F p.1 p.2.1 p.2.2) := by
  refine measurable_from_prod_countable_right fun k => ?_
  exact @measurable_cellIntegral Ω I A m μ _ u (Ω × Ω) (B.prod D) F hA hF k

omit [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] in
theorem secondAverage_measurable (hA : A ≤ m) (hB : B ≤ m)
    (hF : Measurable[A.prod (B.prod D)] F) (k : I) (l : J) :
    Measurable[D] (secondAverage μ u v F k l) := by
  have hF' : Measurable[B.prod D] (fun p : Ω × Ω => firstAverage μ u F k p.1 p.2) :=
    @measurable_cellIntegral Ω I A m μ _ u (Ω × Ω) (B.prod D) F hA hF k
  exact @measurable_cellIntegral Ω J B m μ _ v Ω D _ hB hF' l

theorem pair_resample (hA : A ≤ m) (hB : B ≤ m) (hD : D ≤ m)
    (hu : Measurable[A] u) (hv : Measurable[B] v)
    (hJK : Joint μ A (B ⊔ D) K) (hJH : Joint μ B (A ⊔ D) H)
    (hF : Measurable[A.prod (B.prod D)] F) (hb : ∀ q, |F q| ≤ 1) :
    |(∫ ω, F (ω,(ω,ω)) ∂μ) -
      ∫ ω, secondAverage μ u v F (u ω) (v ω) ω ∂μ| ≤
      (∫ q, |K q - project μ u K q| ∂μ.prod μ) +
       ∫ q, |H q - project μ v H q| ∂μ.prod μ := by
  let f (p : Ω × Ω) := F (p.1,(p.2,p.2))
  let g (p : Ω × Ω) := firstAverage μ u F (u p.2) p.1 p.2
  have hBd : @Measurable Ω Ω (B ⊔ D) B id := measurable_id.mono le_sup_left le_rfl
  have hDb : @Measurable Ω Ω (B ⊔ D) D id := measurable_id.mono le_sup_right le_rfl
  have hf : Measurable[A.prod (B ⊔ D)] f :=
    hF.comp (measurable_fst.prodMk ((hBd.prodMk hDb).comp measurable_snd))
  have hDa : @Measurable Ω Ω (A ⊔ D) D id := measurable_id.mono le_sup_right le_rfl
  have hsnd : @Measurable (Ω × Ω) Ω (B.prod (A ⊔ D)) (A ⊔ D) Prod.snd :=
    measurable_snd
  have hfst : @Measurable (Ω × Ω) Ω (B.prod (A ⊔ D)) B Prod.fst :=
    measurable_fst
  have hg : Measurable[B.prod (A ⊔ D)] g :=
    (firstAverage_measurable (μ := μ) (u := u) hA hF).comp
      (((hu.mono (show A ≤ A ⊔ D from le_sup_left) le_rfl).comp hsnd).prodMk
        (hfst.prodMk (hDa.comp hsnd)))
  have hfb (q : Ω × Ω) : |f q| ≤ 1 := hb _
  have hgb (q : Ω × Ω) : |g q| ≤ 1 := cellIntegral_bound (fun x => hb (x,(q.1,q.2))) _
  have h₁ := resample hJK hA (sup_le hB hD) hu hf hfb
  have h₂ := resample hJH hB (sup_le hA hD) hv hg hgb
  have hx (ω : Ω) : averageAt μ u f (u ω) ω = g (ω,ω) :=
    averageAt_eq_integral (u ω) ω
  have hy (ω : Ω) : averageAt μ v g (v ω) ω = secondAverage μ u v F (u ω) (v ω) ω :=
    averageAt_eq_integral (v ω) ω
  simp_rw [hx] at h₁
  simp_rw [hy] at h₂
  exact (abs_sub_le _ (∫ ω, g (ω,ω) ∂μ) _).trans (add_le_add h₁ h₂)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label
end
