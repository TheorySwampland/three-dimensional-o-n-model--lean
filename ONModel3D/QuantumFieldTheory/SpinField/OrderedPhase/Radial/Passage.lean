module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Association
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Selection

/-! Passage of weighted association through finite windows as in
embedding/association/rank.md, lines 3–5 and continuity/small.md,
lines 25–35 and 68–75. Each fixed window admits repeated site labels. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial

open Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open scoped Topology
open Critical.Activation (fieldLaw quotient)

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]

theorem Positive.of_tendsto [CompactSpace Ω] {ι : Type*} {l : Filter ι} [l.NeBot]
    {μ : ι → ProbabilityMeasure Ω} {ν : ProbabilityMeasure Ω} {w F G : Ω → ℝ}
    (hμ : Tendsto μ l (𝓝 ν)) (hw : Continuous w) (hF : Continuous F) (hG : Continuous G)
    (hp : ∀ᶠ i in l, Positive (μ i).toMeasure w F G) : Positive ν.toMeasure w F G := by
  have ht {f : Ω → ℝ} (hf : Continuous f) :
      Tendsto (fun i => ∫ x, f x ∂(μ i).toMeasure) l (𝓝 (∫ x, f x ∂ν.toMeasure)) :=
    ((ProbabilityMeasure.continuous_integral_continuousMap (⟨f, hf⟩ : C(Ω, ℝ))).tendsto ν).comp hμ
  exact le_of_tendsto_of_tendsto ((ht (hw.mul hF)).mul (ht (hw.mul hG)))
    ((ht hw).mul (ht (hw.mul (hF.mul hG)))) hp

theorem positive_map_iff {Λ : Type*} [TopologicalSpace Λ] [MeasurableSpace Λ] [BorelSpace Λ]
    (μ : Measure Ω) {f : Ω → Λ} {w F G : Λ → ℝ}
    (hf : Continuous f) (hw : Continuous w) (hF : Continuous F) (hG : Continuous G) :
    Positive (μ.map f) w F G ↔ Positive μ (w ∘ f) (F ∘ f) (G ∘ f) := by
  have he {H : Λ → ℝ} (hc : Continuous H) :
      (∫ x, H x ∂μ.map f) = ∫ x, H (f x) ∂μ :=
    integral_map hf.measurable.aemeasurable hc.aestronglyMeasurable
  unfold Positive
  rw [he (H := fun x => w x * F x) (hw.mul hF), he (H := fun x => w x * G x) (hw.mul hG),
    he hw, he (H := fun x => w x * (F x * G x)) (hw.mul (hF.mul hG))]
  rfl

variable {N : ℕ+} {β : ℝ} {x : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {r : Spin N → ℝ}

theorem Associated.of_axis (hν : Face.IsMaximal β x ν) (hβ : 0 < β) (hr : Continuous r)
    (ha : ∀ᶠ m : ℕ in atTop, Associated (fieldLaw β (quotient (m^2)) x (1/m)).toMeasure r) :
    Associated ν.toMeasure r := by
  intro J _ i w hw hp A B hA hB hma hmb
  let H (σ : J → Spin N) := ∏ j, w j (r (σ j))
  have hH : Continuous H :=
    continuous_finsetProd _ fun j _ => (hw j).comp (hr.comp (continuous_apply j))
  have hF := hA.comp (continuous_values hr (id : J → J))
  have hG := hB.comp (continuous_values hr (id : J → J))
  have hf : Continuous (fun (σ : SpinConfiguration N) (j : J) => σ (i j)) :=
    continuous_pi fun j => continuous_apply (i j)
  refine (positive_map_iff ν.toMeasure hf hH hF hG).mp
    (Positive.of_tendsto (tendsto_axis_marginal hν hβ i) hH hF hG ?_)
  filter_upwards [ha] with m hm
  have hc : Continuous (fun (η : Critical.Activation.Cell (m^2) → Spin N) (j : J) =>
      η (quotient (m^2) (i j))) :=
    continuous_pi fun j => continuous_apply (quotient (m^2) (i j))
  exact (positive_map_iff _ hc hH hF hG).mpr
    (hm (fun j => quotient (m^2) (i j)) w hw hp A B hA hB hma hmb)

theorem associated_map_iff {V : Type} [Countable V] {M : ℕ+}
    (μ : Measure (V → Spin M)) {f : Spin M → Spin N} (hf : Continuous f) (hr : Continuous r) :
    Associated (μ.map (fun σ => f ∘ σ)) r ↔ Associated μ (r ∘ f) := by
  have hc : Continuous (fun σ : V → Spin M => f ∘ σ) :=
    continuous_pi fun j => hf.comp (continuous_apply j)
  have he {J : Type} [Fintype J] (i : J → V) (w : J → ℝ → ℝ)
      (hw : ∀ j, Continuous (w j)) (A B : (J → ℝ) → ℝ) (hA : Continuous A) (hB : Continuous B) :=
    positive_map_iff μ hc (w := fun σ => ∏ j, w j (values r i σ j))
      (continuous_finsetProd _ fun j _ => (hw j).comp (hr.comp (continuous_apply (i j))))
      (hA.comp (continuous_values hr i)) (hB.comp (continuous_values hr i))
  constructor
  · intro h J _ i w hw hp A B hA hB hma hmb
    exact (he i w hw A B hA hB).mp (h i w hw hp A B hA hB hma hmb)
  · intro h J _ i w hw hp A B hA hB hma hmb
    exact (he i w hw A B hA hB).mpr (h i w hw hp A B hA hB hma hmb)

theorem Associated.rotate {U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N}
    (h : Associated (rotateLaw U ν).toMeasure r) (hr : Continuous r) :
    Associated ν.toMeasure (r ∘ rotateSpin U) :=
  (associated_map_iff ν.toMeasure (rotateSpin U).continuous hr).mp h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial
end
