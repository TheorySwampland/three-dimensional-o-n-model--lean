module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Choose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Scale.Cross

/-!
# Agreement of two physical shells at fixed mirror height

All three terms in the reflected square have the same limit. That
common value may depend on the extracted subsequence.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a p u : ℝ}
    {c : Part} {n : ℕ → ℕ} {Z : Local c n} {m : ℕ} {Q : Tests}

namespace Tower

open QFTInfra.Lattice.MaximalCorrelation (axisReflection signedPermutation)
open Shell (mirror mirror_nonneg)

variable {E : Type} [AddCommGroup E] [Module ℝ E] {U V : PointSource n}
    {X Y Z' : Observable} {s t : ℕ} {b : ℝ}

namespace Charge

open WardFlux (jac)
open WardFlux.Single (Killing localAction)

variable {ι : Type} {τ : Fin 3 × Fin 3 → ι} {σ : Fin 2 → ι}
    {H : PointSource.Collection ι} {l : Fin m → ι} {y : Config 2 m}
    {V : Point 2 → Point 2} {g : Point 2 → ℝ}

open Tier.Ward (Velocity)

variable {Y : ι → PointSource n} {ρ : ι → ι} {t r : ℝ}

theorem form_difference (hν : IsFreeBoundaryState betaChi ν)
    {X W : Observable} (hX : IsBoundedObservable X) (hY : IsBoundedObservable W) (s : ℕ) :
    form ν s (X - W) (X - W) =
      form ν s X X - 2 * form ν s X W + form ν s W W := by
  have h₁ := hY.smul (-1)
  rw [show X - W = X + (-1:ℝ) • W by rw [neg_one_smul, sub_eq_add_neg],
    form_add ν _ hX h₁ (hX.add h₁), form_comm hν _ hX (hX.add h₁),
    form_add ν _ hX h₁ hX, form_smul, form_smul, form_comm hν _ hY (hX.add h₁),
    form_add ν _ hX h₁ hY, form_smul, form_comm hν _ hY hX]
  ring

theorem Empty.discrepancy_limit (he : Empty H τ) (hν : IsFreeBoundaryState betaChi ν)
    (hn : Tendsto n atTop atTop) (hJ : PointSource.Joint ν Y H)
    (hρ : ∀ a j, (Y (ρ a)).X j = flip ((Y a).X j)) (i : ι) (v : Velocity)
    (q : ℕ) (ht : 0 < t) (ht' : t < accuracy q) :
    Tendsto (fun j => discrepancy ν n
      (Flux.F Y i τ (weight v.field Visitor.cutoff) v.degree) q j
      (Flux.F Y i τ (weight v.field Visitor.cutoff) v.degree t j)) atTop (𝓝 0) := by
  let r := accuracy q
  have hr : 0 < r := accuracy_pos q
  let h := 16 * r
  have hp : 0 < h := by unfold h; positivity
  let s := fun j => ⌊h * n j⌋₊
  let A := weight v.field Visitor.cutoff
  have hA : ContinuousOn A Visitor.unitShell := (weight_continuous v.smooth.continuous).continuousOn
  let F := Flux.F Y i τ A v.degree
  let b := Flux.cross H i τ A v.degree (h/256) ρ i τ A v.degree (h/256) h
  have hc (t u : ℝ) (ht : 0 < t) (ht' : t ≤ r) (hu : 0 < u) (hu' : u ≤ r) :
      Tendsto (fun j => form ν (s j) (F t j) (F u j)) atTop (𝓝 b) := by

    have hl := Flux.cross_limit hν hn hJ hρ ht hA v.degree i τ hu hA v.degree i τ
      (show t + u < h by unfold h; linarith) (β := id) tendsto_id (s := s)
      (PointSource.fraction_limit hn hp)
    have eq : Flux.cross H i τ A v.degree t ρ i τ A v.degree u h = b :=
      he.cross hν hn hJ hρ i v.smooth v.killing (fun w _ => v.homogeneous w) ht
        (by unfold h; linarith) hu (by unfold h; linarith)
    rw [eq] at hl
    exact hl
  have htt := hc t t ht ht'.le ht ht'.le
  have htr := hc t r ht ht'.le hr le_rfl
  have hrr := hc r r hr le_rfl hr le_rfl
  have hl := (htt.sub (htr.const_mul 2)).add hrr
  rw [show b - 2*b + b = 0 by ring] at hl
  exact hl.congr fun j => (form_difference hν (Flux.bounded Y i τ A v.degree t j)
    (Flux.bounded Y i τ A v.degree r j) (s j)).symm

theorem consistent_of_subsequence (hν : IsFreeBoundaryState betaChi ν)
    (hn : Tendsto n atTop atTop) (hρ : ∀ a j, (Y (ρ a)).X j = flip ((Y a).X j))
    (hsub : ∀ φ : ℕ → ℕ, ∀ hφ : StrictMono φ, ∃ ψ : ℕ → ℕ, ∃ hψ : StrictMono ψ,
      ∃ H : PointSource.Collection ι,
        PointSource.Joint ν (fun a => (Y a).along (hφ.comp hψ).tendsto_atTop) H ∧ Empty H τ)
    (i : ι) (v : Velocity) :
    Consistent ν n (Flux.F Y i τ (weight v.field Visitor.cutoff) v.degree) := by
  intro q
  filter_upwards [Ioo_mem_nhdsGT (accuracy_pos q)] with t ht
  refine tendsto_of_subseq_tendsto fun φ hφ => ?_
  obtain ⟨θ,hθ,hχ⟩ := strictMono_subseq_of_tendsto_atTop hφ
  obtain ⟨ψ,hψ,H,hJ,he⟩ := hsub _ hχ
  exact ⟨θ ∘ ψ, he.discrepancy_limit hν (hn.comp (hχ.comp hψ).tendsto_atTop)
    hJ (ρ := ρ) (fun a j => hρ a _) i v q ht.1 ht.2⟩

end Charge

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
