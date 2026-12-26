module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Regular
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Density

/-! A common measurable domain of the endpoint, maximum, minimum, and segment maps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport

open MeasureTheory Set Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a d : ι → ℝ} {K : Set (ι → ℝ)}
  {c : ℝ → ℝ} {p q φ ψ : (ι → ℝ) → ℝ}
  {μ ν : Measure (ι → ℝ)} {π : Measure ((ι → ℝ) × (ι → ℝ))}
local notation "E" => (ι → ℝ)

theorem Regular.map (h : Regular K c π) (hπ : IsPlan μ ν π) : μ.map (Transport.target π) = ν := by
  have he := congrArg (Measure.map Prod.snd) (h.map_target hπ)
  erw [Measure.map_map measurable_snd (measurable_id.prodMk h.target.measurable), hπ.snd] at he
  exact he

/-- Restrict a plan to a single conull measurable domain on which all the needed
differential identities and injectivity properties hold pointwise. -/
theorem Regular.domain (h : Regular (Icc a d) c π) (hπ : IsPlan μ ν π)
    (hp : HasDensity (Icc a d) p μ) (hq : HasDensity (Icc a d) q ν)
    (hdual : Dual (Icc a d) (cost c) π φ ψ) :
    ∃ S : Set E, MeasurableSet S ∧ S ⊆ Icc a d ∧ (∀ᵐ x ∂μ, x ∈ S) ∧
      (∀ x ∈ S, (x, Transport.target π x) ∈ graph (Icc a d) c φ ψ) ∧
      (∀ x ∈ S, DifferentiableAt ℝ (Transport.target π) x) ∧
      ∀ x ∈ S, (diagonal (weight c (x, Transport.target π x)) *
        jac (Transport.target π) x).PosDef := by
  let T := Transport.target π
  have he : ∀ᵐ x ∂μ, (x, T x) ∈ graph (Icc a d) c φ ψ ∧ DifferentiableAt ℝ T x ∧
      (diagonal (weight c (x, T x)) * jac T x).PosDef := by
    filter_upwards [h.ae_target hπ h.ae, h.ae_target hπ (hdual.ae_graph hπ hp hq)] with x hx hg
    exact ⟨hg, hx.2.2.1, hx.2.2.2.2.2⟩
  obtain ⟨B, hB, hm, h0⟩ := exists_measurable_superset_of_null (ae_iff.mp he)
  have hl (x : E) (hx : x ∈ Bᶜ) : (x, T x) ∈ graph (Icc a d) c φ ψ ∧
      DifferentiableAt ℝ T x ∧ (diagonal (weight c (x, T x)) * jac T x).PosDef :=
    not_not.mp (fun h => hx (hB h))
  exact ⟨Bᶜ, hm.compl, fun x hx => interior_subset (hl x hx).1.1,
    compl_mem_ae_iff.mpr h0, fun x hx => (hl x hx).1, fun x hx => (hl x hx).2.1,
    fun x hx => (hl x hx).2.2⟩

theorem Regular.jacobian [IsProbabilityMeasure μ]
    (h : Regular (Icc a d) c π)
    (hp : HasDensity (Icc a d) p μ) (hq : HasDensity (Icc a d) q ν)
    (hc : Smooth c) (ho : IsOptimal μ ν (cost c) π) :
    ∀ᵐ z ∂π, p z.1 = (jac (Transport.target π) z.1).det * q z.2 := by
  have hπ := ho.toIsPlan
  obtain ⟨φ, ψ, hdual⟩ := exists_dual isCompact_Icc (hp.ae_mem measurableSet_Icc)
    (hq.ae_mem measurableSet_Icc) (hc.lipschitzOnWith_cost isCompact_Icc) ho
  obtain ⟨S, hS, hs, ha, hg, hd, hpd⟩ := h.domain hπ hp hq hdual
  have hi : InjOn (Transport.target π) S := by
    intro x hx y hy e
    exact congrArg Prod.fst (hdual.injOn_snd hc (hg x hx) (hg y hy) e)
  have hj := jacobian_eq hp hq isCompact_Icc hS hs ha h.target.measurable
    (h.target.mapsTo.mono_left hs) hi hd (h.map hπ)
  filter_upwards [hπ.ae_fst ((hp.restrict_ac ha).ae_le hj), hπ.ae_fst ha, h.ae] with z hz hs' h'
  rw [← h'.1, hz, abs_of_pos (Linear.det_pos (fun _ => hc.pos _) (hpd _ hs'))]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport
