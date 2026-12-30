module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.GateLocal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Preparation
public import ONModel3D.StatisticalMechanics.FiniteVolume

/-! Move an exterior operator through a signed square reading.
First prove the identity for a two-cell partition. Equality of the
conditional first moments then covers any bounded Borel reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Boundary

open Filter MeasureTheory StatisticalMechanics
open Detection.Positive (square)
open Detection.Positive.Cross (Frame Space)
open Detection.Positive.Cross.Plane (State embed)
open Detection.Positive.Disk (origin extension)
open Detection.Positive.Disk.Split (Outside)
open Selection.Threshold (Fiber)
open Wall (vacuum)
open ContinuousLinearMap (adjoint)
open scoped Topology InnerProductSpace

local notation "Spin" => SpinConfiguration 2

variable {ι : Type*} {P : Fiber} {l : Filter ι} {U : Ultrafilter ι}
    {n d : ι → ℕ} {C : Frame P l} {X Y W : ι → Space} {Z : ι → Spin → ℝ}
    {h : ℕ} {F : Spin → ℝ} {v : Space} {A : State →L[ℝ] State}

open Detection.Positive.Rank (coord)
open Detection.Positive.Disk.Gibbs (Bin)
open CenterPlane (observed observed_le measurable_observed)
open Stiffness.Markov (integral_mul_condExp)
open scoped Classical

private theorem cells {E : Set Spin} (he : MeasurableSet[observed 2 (square h)] E) :
    ∃ b : Bin (fun _ : Detection.Positive.Rank.Patch h => False) (Fin 2),
      b.event 0 = E := by
  obtain ⟨σ⟩ := nonempty_of_isProbabilityMeasure vacuum
  let A := fillRegion (square h) σ ⁻¹' E
  have hA : MeasurableSet A := he.1.preimage (continuous_fill _ _).measurable
  refine ⟨Bin.splitEvent _ hA,?_⟩
  rw [Bin.event_zero]
  ext τ
  refine he.2 (fillRegion (square h) σ (coord h τ)) τ fun x hx => ?_
  rw [fillRegion,dite_eq_left (show x ∈ square h from hx)]
  rfl

private theorem gate (b : Bin (fun _ : Detection.Positive.Rank.Patch h => False) (Fin 2))
    (x y : State) :
    (∫ σ in b.event 0, embed x σ * embed y σ ∂vacuum) = ⟪b.operator 0 x,y⟫_ℝ := by
  rw [← integral_indicator (b.event_measurable 0),Bin.operator_apply,
    ← embed.inner_map_map,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Detection.Positive.Disk.Cone.part_ae (b.event_measurable 0) (embed x)]
    with σ he
  rw [Real.inner_apply]
  change _ = Detection.Positive.Disk.Cone.part (b.event_measurable 0) (embed x) σ * embed y σ
  rw [he]
  by_cases hσ : σ ∈ b.event 0 <;> simp [hσ]

private theorem set_pair {hh : 1 ≤ h} (ha : Outside hh A) (x y : State)
    (E : Set Spin) (he : MeasurableSet[observed 2 (square h)] E) :
    (∫ σ in E, embed (A x) σ * embed y σ ∂vacuum) =
      ∫ σ in E, embed x σ * embed (adjoint A y) σ ∂vacuum := by
  obtain ⟨b,rfl⟩ := cells he
  have hc := ha ((extension hh).reduce (b.operator 0)) x
  rw [(extension hh).exact_of_local (b.gate_local _ _)] at hc
  rw [gate,gate,← hc,ContinuousLinearMap.adjoint_inner_right]

def form (F : Spin → ℝ) (x y : Space) := ∫ σ, x σ * y σ * F σ ∂vacuum

theorem exchange {hh : 1 ≤ h} (ha : Outside hh A) (x y : State)
    (hm : Measurable F) (hb : ∀ σ, |F σ| ≤ 1) (hd : DependsOn F (square h : Set Site)) :
    form F (embed (A x)) (embed y) = form F (embed x) (embed (adjoint A y)) := by
  let g (u v : State) := fun σ => embed u σ * embed v σ
  have hi (u v) : Integrable (g u v) vacuum :=
    (Lp.memLp (embed u)).integrable_mul (Lp.memLp (embed v))
  have hf := (measurable_observed hm hd).stronglyMeasurable
  have hz (u v) : form F (embed u) (embed v) =
      ∫ σ, (vacuum[g u v | observed 2 (square h)]) σ * F σ ∂vacuum :=
    integral_mul_condExp (hi u v) hf ((hi u v).mul_bdd hm.aestronglyMeasurable
      (.of_forall fun σ => (Real.norm_eq_abs _).trans_le (hb σ)))
  rw [hz,hz]
  have hd' := observed_le 2 (square h)
  have he : vacuum[g (A x) y | observed 2 (square h)] =ᵐ[vacuum]
      vacuum[g x (adjoint A y) | observed 2 (square h)] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hd' (hi _ _)
      (fun _ _ _ => integrable_condExp.integrableOn) ?_
      stronglyMeasurable_condExp.aestronglyMeasurable
    intro E hE _
    rw [setIntegral_condExp hd' (hi _ _) hE]
    exact set_pair ha x y E hE
  exact integral_congr_ae (he.mul (.refl _ _))

theorem vacuum_form {hh : 1 ≤ h} (ha : Outside hh A) (y : State)
    (hm : Measurable F) (hb : ∀ σ, |F σ| ≤ 1) (hd : DependsOn F (square h : Set Site))
    (hv : ⇑v =ᵐ[vacuum] F) :
    form F (embed (A origin)) (embed y) = ⟪v,embed (adjoint A y)⟫_ℝ := by
  rw [exchange ha _ _ hm hb hd,form,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Detection.Positive.Disk.Gibbs.constant,hv] with σ hx hy
  rw [Real.inner_apply,hx,one_mul,hy,mul_comm]

theorem form_bound (hm : Measurable F) (hb : ∀ σ, |F σ| ≤ 1) (x y z : Space) :
    dist (form F x z) (form F y z) ≤ dist x y * ‖z‖ := by
  have hd (σ) : ‖z σ * F σ‖ ≤ ‖z σ‖ := by
    rw [norm_mul,Real.norm_eq_abs (F σ)]
    exact mul_le_of_le_one_right (norm_nonneg _) (hb σ)
  have ht : MemLp (fun σ => z σ * F σ) 2 vacuum := (Lp.memLp z).mono
    ((Lp.memLp z).aestronglyMeasurable.mul hm.aestronglyMeasurable) (.of_forall hd)
  let w := ht.toLp _
  have hw : ‖w‖ ≤ ‖z‖ := Lp.norm_le_norm_of_ae_le (ht.coeFn_toLp.mono fun σ hσ =>
    (congrArg norm hσ).trans_le (hd σ))
  have hv (u : Space) : form F u z = ⟪w,u⟫_ℝ := by
    rw [form,L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ht.coeFn_toLp] with σ hσ
    rw [Real.inner_apply,show w σ = _ from hσ,mul_assoc,mul_comm]
  rw [hv,hv,Real.dist_eq,← inner_sub_right,dist_eq_norm,mul_comm]
  exact (abs_real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_right hw (norm_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Boundary
end
