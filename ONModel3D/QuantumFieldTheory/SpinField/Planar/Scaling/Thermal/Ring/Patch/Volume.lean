module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Patch.Star

/-! The two finite stars are retained exactly when enlarging a free
volume. After extending the smaller couplings by zero, Ginibre comparison
restores the extra bonds on the larger graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Patch

open Filter MeasureTheory StatisticalMechanics PhaseDiagram NonGaussian

variable {V W E D : Type} [Fintype V] [Fintype W] [Fintype E] [Fintype D]

private theorem integral_restrict (ι : V ↪ W) {F : (V → Circle) → ℝ} (hF : Continuous F) :
    (∫ z, F (z ∘ ι) ∂XY.product W) = ∫ z, F z ∂XY.product V := by
  let π : (W → Circle) →* (V → Circle) :=
    ⟨⟨fun z => z ∘ ι, rfl⟩, fun _ _ => rfl⟩
  have hc : Continuous π := continuous_pi fun i => continuous_apply (ι i)
  have hs : Function.Surjective π := by
    intro z
    exact ⟨Function.extend ι z 1, funext fun i => ι.injective.extend_apply z 1 i⟩
  have h : MeasurePreserving π (XY.product W) (XY.product V) :=
    MonoidHom.measurePreserving hc hs (by simp)
  exact (integral_map h.aemeasurable hF.aestronglyMeasurable).symm.trans
    (congrArg (fun μ => ∫ z, F z ∂μ) h.map_eq)

/-- Comparison of an ordinary dipole under compatible injections
of the vertices and the labelled bonds of two finite XY graphs. -/
theorem dipole_mono (g : Bridge.Graph V E) (G : Bridge.Graph W D)
    (ι : V ↪ W) (κ : E ↪ D)
    (hl : ∀ e, G.left (κ e) = ι (g.left e)) (hr : ∀ e, G.right (κ e) = ι (g.right e))
    (hJ : ∀ e, g.coupling e ≤ G.coupling (κ e)) (a b : V) :
    XY.fourier g.charge g.coupling (XY.evaluation a / XY.evaluation b) ≤
      XY.fourier G.charge G.coupling (XY.evaluation (ι a) / XY.evaluation (ι b)) := by
  let J := Function.extend κ g.coupling (0 : D → ℝ)
  have hj (e : E) : J (κ e) = g.coupling e := κ.injective.extend_apply _ _ e
  have hz (f) (hf : f ∉ Set.range κ) : J f = 0 := Function.extend_apply' _ _ f hf
  have hb (f : D) : 0 ≤ J f ∧ J f ≤ G.coupling f := by
    by_cases hf : f ∈ Set.range κ
    · obtain ⟨e, rfl⟩ := hf
      rw [hj]
      exact ⟨g.nonneg e, hJ e⟩
    rw [hz _ hf]
    exact ⟨le_rfl, G.nonneg _⟩

  have hw (z : W → Circle) : XY.angleWeight g.charge g.coupling 1 (z ∘ ι) =
      XY.angleWeight G.charge J 1 z := by
    unfold XY.angleWeight
    refine congrArg Real.exp <| Fintype.sum_of_injective κ κ.injective _ _ ?_ ?_
    · intro f hf
      rw [hz f hf, zero_mul]
    · intro e
      rw [hj]
      have he : G.charge (κ e) z = g.charge e (z ∘ ι) := by
        change z (G.left (κ e)) / z (G.right (κ e)) = _
        rw [hl, hr]
        rfl
      rw [he, Pi.one_apply, Pi.one_apply]
  rw [XY.fourier_eq, XY.fourier_eq]
  refine le_trans (le_of_eq ?_) (XY.comparison G.charge (fun f => (hb f).1)
    (fun f => (hb f).2) 1 _ 1)
  let f := XY.realTest (XY.evaluation a / XY.evaluation b) 1
  have hW := XY.continuous_angleWeight g.charge g.coupling 1
  rw [XY.angleAverage, XY.angleAverage, XY.partition, XY.partition,
    ← integral_restrict ι (f.continuous.fun_mul hW), ← integral_restrict ι hW]
  simp only [hw]
  rfl

/-- Inclusion of the vertex indices for nested free volumes. -/
def inclusion {X : Type} {S T : Finset X} (h : S ⊆ T) : ↥S ↪ ↥T :=
  (Function.Embedding.refl X).subtypeMap h

private def spoke (ι : V ↪ W) (A : Finset V) : ↥A ↪ ↥(A.map ι) :=
  ι.subtypeMap (fun _ hx => Finset.mem_map_of_mem ι hx)

variable {β t : ℝ} {Λ Λ' : Finset Site}

/-- The finite-strength comparison is made before sending either star
to full strength. The sites of each star are mapped only once. -/
theorem ratio_mono (hβ : 0 ≤ β) (hΛ : Λ ⊆ Λ') (A B : Finset ↥Λ) (a b : ↥Λ) (ht : 0 ≤ t) :
    let ι := inclusion hΛ
    ratio (Bridge.freeGraph hβ Λ) A B a b t ≤
      ratio (Bridge.freeGraph hβ Λ') (A.map ι) (B.map ι) (ι a) (ι b) t := by
  intro ι
  rw [ratio_eq _ _ _ _ _ ht, ratio_eq _ _ _ _ _ ht]
  let κ := inclusion (XY.Current.internal_mono hΛ)
  let κ' := κ.sumMap ((spoke ι A).sumMap (spoke ι B))
  refine dipole_mono _ _ ι κ' ?_ ?_ ?_ a b
  · rintro (e | x | y) <;> rfl
  · rintro (e | x | y) <;> rfl
  · rintro (e | x | y) <;> exact le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Patch
