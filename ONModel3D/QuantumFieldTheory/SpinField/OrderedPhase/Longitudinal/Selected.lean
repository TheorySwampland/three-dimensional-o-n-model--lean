module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.ObliqueLimit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Face.SelectionLimit

/-! The local limit in longitudinal-zero/proof.md (5). Restrict the
selected field states to the fixed observation window before rotating
and reweighting. The discarded initial segment depends only on the
window and no nonemptiness hypothesis is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open MeasureTheory ProbabilityTheory Filter StatisticalMechanics.PhaseDiagram
open scoped Topology
open Critical.Charge (Residual axisSum)
open Critical.Activation (fieldState fieldLaw Cell quotient quotient_eventual)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem tendsto_field_marginal {κ : Type*} {l : Filter κ}
    {T : κ → Type} [∀ n, AddCommGroup (T n)] [∀ n, Fintype (T n)]
    {π : ∀ n, Site →+ T n} {H : κ → ℝ} {e : Fin N} (Λ : Finset Site)
    (hi : ∀ n, Set.InjOn (π n) (Λ : Set Site))
    (ht : Tendsto (fun n => fieldState β (π n) e (H n)) l (𝓝 ν)) :
    Tendsto (fun n => (fieldLaw β (π n) e (H n)).map
        (fun η => η ∘ patchEmbedding (π n) Λ (hi n)))
      l (𝓝 (ν.map (fun σ (x : ↥Λ) => σ x.val))) := by
  have hc : Continuous (fun (σ : SpinConfiguration N) (x : ↥Λ) => σ x.val) :=
    continuous_pi fun x => continuous_apply x.val
  refine (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht hc).congr fun n => ?_
  apply ProbabilityMeasure.toMeasure_injective
  simp only [fieldState,periodLaw,ProbabilityMeasure.toMeasure_map,
    Measure.map_map hc.measurable (continuous_extendPeriod N (π n)).measurable]
  rfl

variable {i j : Fin N} {u v z : Residual i j} {c d p : ℝ} {F : ℝ → ℝ}

theorem variance_selected_le (hij : i ≠ j) (hN : 3 ≤ N.val) (hβ : 0 < β)
    (hν : Face.IsMaximal β u.val ν) (huv : u ≠ v) (huz : u ≠ z) (hvz : v ≠ z)
    (hcd : c^2 + d^2 = 1) (hd : 0 ≤ d) (Λ : Finset Site) (hF : IsRecordResponse F)
    (ω : ↥Λ → Sparse.Record) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (b : ↥Λ → ℝ) :
    let μ := ν.map (fun σ (x : ↥Λ) => σ x.val)
    let ρ := reweight (μ.map (fun η a => rotateSpin
      (oblique (x := u.val) (y := v.val) (fun e => huv (Subtype.ext e)) hcd) (η a)))
      (continuous_localRecordWeight u.val hF ω p) (localRecordWeight_pos u.val hF ω hp)
    variance (axisSum v.val b) ρ.toMeasure ≤ ∫ η, (axisSum z.val b η)^2 ∂ρ.toMeasure := by
  have hs : Tendsto (fun m : ℕ => m^2) atTop atTop := tendsto_pow_atTop (by decide)
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hs.eventually (quotient_eventual Λ))
  let π := fun n : ℕ => quotient ((n+m)^2)
  let H := fun n : ℕ => 1/((n+m:ℕ):ℝ)
  have hi (n : ℕ) : Set.InjOn (π n) (Λ : Set Site) := hm (n+m) (Nat.le_add_left m n)
  have ht : Tendsto (fun n => fieldState β (π n) u.val (H n)) atTop (𝓝 ν) :=
    (hν.tendsto_fieldState hN hβ).comp (tendsto_add_atTop_nat m)
  exact variance_oblique_limit_le (T := fun n : ℕ => Cell ((n+m)^2)) hij hβ.le π
    (fun n => patchEmbedding (π n) Λ (hi n)) H (fun n => by unfold H; positivity)
    huv huz hvz hcd hd (tendsto_field_marginal Λ hi ht) hF ω hp b

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
