module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Dual
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Midpoint
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.FibreDerivative
import ONModel3D.StatisticalMechanics.FixedCenter.Five.Potential.Result

/-! Almost sure differentiability and weighted positivity of the actual transport map.
The midpoint gradient is Lipschitz, and its weighted curvature bounds control both
inverse maps. This avoids second differentiability assumptions on either endpoint potential. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport

open MeasureTheory Set Matrix

variable {ι : Type*} [Fintype ι] {c : ℝ → ℝ} {s H : ℝ}
  {φ ψ p q : (ι → ℝ) → ℝ} {a d : ι → ℝ} {g : (ι → ℝ) → ι → ℝ}
  {μ ν : Measure (ι → ℝ)} {π : Measure ((ι → ℝ) × (ι → ℝ))}
local notation "E" => (ι → ℝ)
local notation "P" => ((ι → ℝ) × (ι → ℝ))

theorem Dual.unique_fst (h : Dual (Icc a d) (cost c) π φ ψ) (hc : Smooth c)
    (hs : π.support ⊆ Icc a d ×ˢ Icc a d) {z : P} (hz : z ∈ graph (Icc a d) c φ ψ) :
    ∀ b ∈ π.support, Prod.fst b = z.1 → b = z := by
  classical
  rintro ⟨x, y⟩ hb e
  change x = z.1 at e
  subst x
  have he := h.forward_eq hc hz.1 (hs hb).2 (h.eq_of_mem_support hc hb) hz.2.2.2.1
  exact Prod.ext rfl (he.symm.trans (h.forward_eq_of_mem hc hz))

theorem Dual.unique_snd (h : Dual (Icc a d) (cost c) π φ ψ) (hc : Smooth c)
    (hs : π.support ⊆ Icc a d ×ˢ Icc a d) {z : P} (hz : z ∈ graph (Icc a d) c φ ψ) :
    ∀ b ∈ π.support, Prod.snd b = z.2 → b = z := by
  classical
  rintro ⟨x, y⟩ hb e
  change y = z.2 at e
  subst y
  have he := h.backward_eq hc (hs hb).1 hz.2.1 (h.eq_of_mem_support hc hb) hz.2.2.2.2
  exact Prod.ext (he.symm.trans (h.backward_eq_of_mem hc hz)) rfl

variable [DecidableEq ι]

private theorem regular_of_inverse [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hp : HasDensity (Icc a d) p μ) (hq : HasDensity (Icc a d) q ν)
    (h : Dual (Icc a d) (cost c) π φ ψ) (hc : Smooth c) (hπ : IsPlan μ ν π)
    {X Y : E → E} (hX : ∀ z ∈ π.support, X (point s z) = z.1)
    (hY : ∀ z ∈ π.support, Y (point s z) = z.2)
    (hder : ∀ᵐ z ∂π, DifferentiableAt ℝ X (point s z) ∧ DifferentiableAt ℝ Y (point s z))
    (hpos : ∀ᵐ z ∂π, IsUnit (jac X (point s z)).det → IsUnit (jac Y (point s z)).det →
        (diagonal (weight c z) * (jac Y (point s z) * (jac X (point s z))⁻¹)).PosDef) :
    Regular (Icc a d) c π := by
  have hK := hπ.isCompact_support hp hq isCompact_Icc
  have hbox := hπ.support_subset hp hq isClosed_Icc
  have hu := ae_isUnit_det_of_recovery measurable_fst
    (show π.map Prod.fst ≪ volume by rw [hπ.fst]; exact hp.absolutelyContinuous)
    hX (hder.mono fun _ hz => hz.1)
  have hv := ae_isUnit_det_of_recovery measurable_snd
    (show π.map Prod.snd ≪ volume by rw [hπ.snd]; exact hq.absolutelyContinuous)
    hY (hder.mono fun _ hz => hz.2)
  refine ⟨h.endpoint_target hc hπ hp hq, h.endpoint_source hc hπ hp hq, ?_⟩
  filter_upwards [Measure.support_mem_ae, h.ae_graph hπ hp hq, hu, hv, hder, hpos]
    with z hz hg hM hN hd hpd
  have hx := h.unique_fst hc hbox hg
  have hy := h.unique_snd hc hbox hg
  have hx' : z.1 ∈ interior (Prod.fst '' π.support) := by rw [hπ.support_fst hp hq]; exact hg.1
  have hy' : z.2 ∈ interior (Prod.snd '' π.support) := by rw [hπ.support_snd hp hq]; exact hg.2.1
  have ht := hasFDerivAt_fibreMax hK continuous_fst continuous_snd (continuous_point s)
    hx' hx hX hY hM (hasFDerivAt_jac hd.1) (hasFDerivAt_jac hd.2)
  have hu := hasFDerivAt_fibreMax hK continuous_snd continuous_fst (continuous_point s)
    hy' hy hY hX hN (hasFDerivAt_jac hd.2) (hasFDerivAt_jac hd.1)
  refine ⟨fibreMax_unique hK continuous_fst continuous_snd hz hx,
    fibreMax_unique hK continuous_snd continuous_fst hz hy,
    ht.differentiableAt, hu.differentiableAt, ?_, ?_⟩
  · unfold target source
    rw [jac_eq_of_hasFDerivAt ht, jac_eq_of_hasFDerivAt hu, Matrix.mul_inv_rev,
      nonsing_inv_nonsing_inv _ hM]
  · unfold target
    rw [jac_eq_of_hasFDerivAt ht]
    exact hpd hM hN

/-- A twice continuously differentiable cost of positive bounded curvature and
bounded slope gives ordinary derivatives at almost every pair of endpoints. -/
theorem regular [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hp : HasDensity (Icc a d) p μ) (hq : HasDensity (Icc a d) q ν)
    (hc : Smooth c) (hbound : ∀ x, deriv (deriv c) x ≤ 1)
    (hslope : ∀ x, |deriv c x| ≤ H) (hπ : IsOptimal μ ν (cost c) π) :
    Regular (Icc a d) c π := by
  obtain ⟨φ, ψ, h⟩ := exists_dual isCompact_Icc (hp.ae_mem measurableSet_Icc)
    (hq.ae_mem measurableSet_Icc) (hc.lipschitzOnWith_cost isCompact_Icc) hπ
  have hs : (1 / 2 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  obtain ⟨_, g, -, hL, -, he, hsym, hb⟩ :=
    Potential.exists_gradient isCompact_Icc (hp.ae_mem measurableSet_Icc).exists
      hc hbound hslope hs h
  have hsupp := hπ.toIsPlan.support_subset hp hq isClosed_Icc
  have hext : ExtendsSpeed π c (1 / 2) g := by
    refine ⟨hL, fun z hz => ?_⟩
    exact he z.1 (hsupp hz).1 z.2 (hsupp hz).2 (h.eq_of_mem_support hc hz)
  have hd := hext.ae_differentiableAt hc hπ.toIsPlan hp.absolutelyContinuous
    (hπ.toIsPlan.isCompact_support hp hq isCompact_Icc)
  apply regular_of_inverse hp hq h hc hπ.toIsPlan
    (fun z hz => hext.recover_fst hc hz) (fun z hz => hext.recover_snd hc hz)
  · filter_upwards [hd, Measure.support_mem_ae] with z hz hz'
    exact ⟨(hext.deriv_recover hc hz' hz _).differentiableAt,
      (hext.deriv_recover hc hz' hz _).differentiableAt⟩
  · filter_upwards [hd, Measure.support_mem_ae] with z hz hz'
    rw [jac_eq_of_hasFDerivAt (hext.deriv_recover hc hz' hz (1 / 2)),
      jac_eq_of_hasFDerivAt (hext.deriv_recover hc hz' hz (1 / 2 - 1))]
    intro hx hy
    refine recovery_posDef (fun i => hc.pos _) ?_ ?_ hx hy
    · intro u v
      rw [jac_mulVec, jac_mulVec]
      exact (hsym _ _ hz.hasFDerivAt).1 u v
    · intro v
      rw [jac_mulVec]
      exact hb _ (hsupp hz').1 _ (hsupp hz').2 (h.eq_of_mem_support hc hz')
        _ hz.hasFDerivAt v

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport
