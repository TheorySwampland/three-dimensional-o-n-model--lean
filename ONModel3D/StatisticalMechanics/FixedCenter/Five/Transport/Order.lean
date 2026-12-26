module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Domain
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Row
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Balance

/-! Order of the optimal split on a box, order.md (1)–(2), for smooth costs.
The two complementary principal minors control the product of the densities pulled
back by the maximum and the minimum. Their masses force equality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport

open MeasureTheory Set Matrix Linear

variable {ι : Type*} [Fintype ι] {a d : ι → ℝ} {c : ℝ → ℝ} {H : ℝ}
  {p q : (ι → ℝ) → ℝ} {μ ν : Measure (ι → ℝ)} {π : Measure ((ι → ℝ) × (ι → ℝ))}
local notation "E" => (ι → ℝ)

private theorem row_balance [DecidableEq ι] (hp : HasDensity (Icc a d) p μ)
    (hq : HasDensity (Icc a d) q ν) (h : Cross (Icc a d) p q)
    {x y b : E} {L : Matrix ι ι ℝ} (hx : x ∈ Icc a d) (hy : y ∈ Icc a d)
    (hb : ∀ i, 0 < b i) (hL : (diagonal b * L).PosDef)
    (he : p x = |L.det| * q y) (s : Set ι) :
    p x ^ 2 ≤ (|(rowMix s L).det| * p (x ⊔ y)) * (|(rowMix sᶜ L).det| * q (x ⊓ y)) := by
  have hdet : |L.det| ≤ |(rowMix s L).det| * |(rowMix sᶜ L).det| := by
    rw [abs_of_pos (det_pos hb hL), ← abs_mul]
    exact (det_le_rowMix_mul_compl hb hL s).trans (le_abs_self _)
  calc
    p x ^ 2 = p x * q y * |L.det| := by rw [sq, mul_assoc, mul_comm (q y), ← he]
    _ ≤ p (x ⊔ y) * q (x ⊓ y) * (|(rowMix s L).det| * |(rowMix sᶜ L).det|) :=
      mul_le_mul (h x hx y hy) hdet (abs_nonneg _)
        ((mul_nonneg (hp.pos x hx).le (hq.pos y hy).le).trans (h x hx y hy))
    _ = _ := by ring

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem Regular.ordered [DecidableEq ι] (hr : Regular (Icc a d) c π)
    (hp : HasDensity (Icc a d) p μ) (hq : HasDensity (Icc a d) q ν)
    (h : Cross (Icc a d) p q) (hc : Smooth c) (ho : IsOptimal μ ν (cost c) π) :
    ∀ᵐ z ∂π, z.2 ≤ z.1 := by
  have hπ := ho.toIsPlan
  obtain ⟨φ, ψ, hdual⟩ := exists_dual isCompact_Icc (hp.ae_mem measurableSet_Icc)
    (hq.ae_mem measurableSet_Icc) (hc.lipschitzOnWith_cost isCompact_Icc) ho
  obtain ⟨S, hS, hs, ha, hg, hd, hpd⟩ := hr.domain hπ hp hq hdual
  let T := Transport.target π
  let U (x : E) := x ⊔ T x
  let W (x : E) := x ⊓ T x
  have ht : MapsTo T S (Icc a d) := hr.target.mapsTo.mono_left hs
  have hu : MapsTo U S (Icc a d) := fun x hx =>
    ⟨(hs hx).1.trans le_sup_left, sup_le (hs hx).2 (ht hx).2⟩
  have hw : MapsTo W S (Icc a d) := fun x hx =>
    ⟨le_inf (hs hx).1 (ht hx).1, inf_le_left.trans (hs hx).2⟩
  have hi : InjOn T S := fun x hx y hy e =>
    congrArg Prod.fst (hdual.injOn_snd hc (hg x hx) (hg y hy) e)
  have hui : InjOn U S := fun x hx y hy e =>
    congrArg Prod.fst (hdual.injOn_sup hc (hg x hx) (hg y hy) e)
  have hwi : InjOn W S := fun x hx y hy e =>
    congrArg Prod.fst (hdual.injOn_inf hc (hg x hx) (hg y hy) e)
  have harea := area_sup hS hr.target.measurable hd hui
  have harea' := area_inf hS hr.target.measurable hd hwi
  have hj := jacobian_eq hp hq isCompact_Icc hS hs ha hr.target.measurable
    ht hi hd (hr.map hπ)
  have hfix : ∀ᵐ x ∂μ, U x = x := by
    apply harea.ae_identity hp hS hs ha hu (fun _ _ => le_sup_left)
    refine ae_eq_of_balance ((hp.continuousOn.integrableOn_compact isCompact_Icc).mono_set hs)
      (harea.mass hp isCompact_Icc hu).1 (harea'.mass hq isCompact_Icc hw).1
      (hp.integral_one hS hs ha) (harea.mass_le hp isCompact_Icc hu)
      (harea'.mass_le hq isCompact_Icc hw) ?_
    filter_upwards [ae_restrict_mem hS, hj] with x hx he
    exact ⟨(hp.pos x (hs hx)).le, mul_nonneg (abs_nonneg _) (hp.pos _ (hu hx)).le,
      mul_nonneg (abs_nonneg _) (hq.pos _ (hw hx)).le, row_balance hp hq h (hs hx) (ht hx)
        (fun _ => hc.pos _) (hpd _ hx) he _⟩
  filter_upwards [hπ.ae_fst hfix, hr.ae] with z hz hreg
  rw [← hreg.1]
  exact le_sup_right.trans_eq hz

/-- Smooth separable optimal costs enforce order under the two-density lattice inequality. -/
theorem IsOptimal.ordered (hπ : IsOptimal μ ν (cost c) π)
    (hp : HasDensity (Icc a d) p μ) (hq : HasDensity (Icc a d) q ν)
    (h : Cross (Icc a d) p q) (hc : Smooth c)
    (hbound : ∀ x, deriv (deriv c) x ≤ 1) (hslope : ∀ x, |deriv c x| ≤ H) :
    ∀ᵐ z ∂π, z.2 ≤ z.1 := by
  classical
  exact (regular hp hq hc hbound hslope hπ).ordered hp hq h hc hπ

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport
