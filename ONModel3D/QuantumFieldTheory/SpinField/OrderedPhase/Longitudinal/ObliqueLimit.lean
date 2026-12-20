module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Oblique
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.LocalRecord

/-! The oblique change of axes commutes with restriction to a fixed window.
The posterior comparison therefore passes to a weak limit of field marginals
even when the finite groups and window embeddings vary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open MeasureTheory ProbabilityTheory Filter StatisticalMechanics.PhaseDiagram
open scoped Topology
open Critical.Charge (Residual axisSum continuous_axisSum)
open Critical.Activation (fieldLaw)

variable {N : ℕ+} {I : Type} [Fintype I] {c d : ℝ}

theorem axisMarginal_eq_map_fieldLaw {T : Type} [AddCommGroup T] [Fintype T]
    (β : ℝ) (π : Site →+ T) (ι : I ↪ T) (H : ℝ) {x y : Fin N} (hxy : x ≠ y)
    (hcd : c^2 + d^2 = 1) :
    axisMarginal β π x y (fun _ => H*c) (fun _ => H*d) ι =
      ((fieldLaw β π x H).map (fun η => η ∘ ι)).map
        (fun η a => rotateSpin (oblique hxy hcd) (η a)) := by
  let U := oblique hxy hcd
  have hm : Measurable (fun η : T → Spin N => η ∘ ι) :=
    (continuous_pi fun a => continuous_apply (ι a)).measurable
  have hT : Measurable (fun (η : T → Spin N) a => rotateSpin U (η a)) :=
    (continuous_pi fun a => (rotateSpin U).continuous.comp (continuous_apply a)).measurable
  have hI : Measurable (fun (η : I → Spin N) a => rotateSpin U (η a)) :=
    (continuous_pi fun a => (rotateSpin U).continuous.comp (continuous_apply a)).measurable
  have he : (axisLaw β π x y (fun _ => H*c) (fun _ => H*d)).toMeasure =
      (fieldLaw β π x H).toMeasure.map (fun η a => rotateSpin U (η a)) :=
    (map_fieldLaw_oblique β π H hxy hcd).symm
  apply ProbabilityMeasure.toMeasure_injective
  simp only [axisMarginal, ProbabilityMeasure.toMeasure_map, he]
  rw [Measure.map_map hm hT, Measure.map_map hI hm]
  rfl

variable {i j : Fin N} {u v z : Residual i j} {β p : ℝ} {F : ℝ → ℝ}

theorem variance_oblique_limit_le {κ : Type*} {l : Filter κ} [l.NeBot]
    {T : κ → Type} [∀ n, AddCommGroup (T n)] [∀ n, Fintype (T n)]
    {μ : ProbabilityMeasure (I → Spin N)} (hij : i ≠ j) (hβ : 0 ≤ β)
    (π : ∀ n, Site →+ T n) (ι : ∀ n, I ↪ T n) (H : κ → ℝ) (hH : ∀ n, 0 ≤ H n)
    (huv : u ≠ v) (huz : u ≠ z) (hvz : v ≠ z) (hcd : c^2 + d^2 = 1) (hd : 0 ≤ d)
    (hμ : Tendsto (fun n => (fieldLaw β (π n) u.val (H n)).map (fun η => η ∘ ι n))
      l (𝓝 μ))
    (hF : IsRecordResponse F) (ω : I → Sparse.Record) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (b : I → ℝ) :
    let ρ := reweight (μ.map (fun η a => rotateSpin
      (oblique (x := u.val) (y := v.val) (fun e => huv (Subtype.ext e)) hcd) (η a)))
      (continuous_localRecordWeight u.val hF ω p) (localRecordWeight_pos u.val hF ω hp)
    variance (axisSum v.val b) ρ.toMeasure ≤ ∫ η, (axisSum z.val b η)^2 ∂ρ.toMeasure := by
  have huv' : u.val ≠ v.val := fun e => huv (Subtype.ext e)
  let U := oblique huv' hcd
  have hc : Continuous (fun (η : I → Spin N) a => rotateSpin U (η a)) :=
    continuous_pi fun a => (rotateSpin U).continuous.comp (continuous_apply a)
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ hc
  refine variance_le_reweight_limit (continuous_localRecordWeight u.val hF ω p)
    (localRecordWeight_pos u.val hF ω hp) (continuous_axisSum v.val b)
    (continuous_axisSum z.val b) ht (Eventually.of_forall fun n => ?_)
  have h := variance_marginalRecord_le hij hβ (π n) huv huz hvz
    (fun _ => H n*c) (fun _ => H n*d) (fun _ => mul_nonneg (hH n) hd) hF (ι n) ω hp b
  rw [axisMarginal_eq_map_fieldLaw β (π n) (ι n) (H n) huv' hcd] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
