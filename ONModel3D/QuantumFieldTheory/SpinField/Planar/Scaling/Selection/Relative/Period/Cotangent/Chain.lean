module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Calibrate

/-! A complex jet on a real stationary quotient lifts to a centered
arc before imposing stationarity. The chain rule for Euler velocity
therefore reads the full derivative of a representative, including
the coefficient at the cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Cotangent

open Terminal Measured Selection.Valuation MvPowerSeries
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing read_box complexSeries complexSeries_X)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read read_tail read_kill residue_read
  restricted restricted_tail)

variable {ι : Type} [Fintype ι] {F : ι → MvPowerSeries ι ℝ}
    {n M : ℕ} (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n)

theorem lift (hz : ∀ i, constantCoeff (F i) = 0) (hn : n ≤ M) :
    ∃ a : Arc ι, IsLocalHom a ∧
      ∀ p : MvPowerSeries ι ℝ, reduction n (a (complexSeries ι p)) = (ψ (read F M p)).val := by
  choose z h using fun i => reduction_surjective n (position ψ i)
  have hc (i : ι) : PowerSeries.constantCoeff (z i) = 0 := by
    rw [← constant_reduction n,h,position,constant_project hz,residue_read,
      constantCoeff_X,Complex.ofReal_zero]
  have he := hasSubst_of_constantCoeff_zero hc
  let a : Arc ι := substAlgHom he
  have ha : IsLocalHom a := by
    constructor
    intro p hp
    rw [isUnit_iff_constantCoeff,isUnit_iff_ne_zero]
    intro h₀
    have hv : PowerSeries.constantCoeff (a p) = 0 := by
      unfold a
      rw [substAlgHom_apply]
      exact constantCoeff_subst_eq_zero he hc h₀
    exact (hp.map PowerSeries.constantCoeff).ne_zero hv
  let φ := (readJet n).comp a
  have hl : IsLocalHom φ := by
    have := readJet_local n
    exact ⟨fun p hp => isUnit_of_map_unit a p (isUnit_of_map_unit (readJet n) _ hp)⟩
  let R := (UniqueCFT.Rigidity.Arc.realForm n).val.comp ψ
  have hv (i : ι) : restricted φ (X i) = R (read F M (X i)) := by
    change reduction n (a (complexSeries ι (X i))) = _
    rw [complexSeries_X,show a (X i) = z i from substAlgHom_X he i,h]
    rfl
  refine ⟨a,ha,fun p => ?_⟩
  change restricted φ p = R (read F M p)
  rw [read_box _ (restricted_tail M φ hn hl),read_box _ (read_tail F M)]
  simp only [map_sum,map_mul,map_prod,map_pow,AlgHom.commutes,hv]

theorem chain (hz : ∀ i, constantCoeff (F i) = 0) (hn : n ≤ M)
    (p : MvPowerSeries ι ℝ) :
    euler n (ψ (read F M p)).val =
      ∑ i, (ψ (read F M (pderiv i p))).val * euler n (position ψ i) := by
  obtain ⟨a,ha,h⟩ := lift ψ hz hn
  rw [← h,euler_apply,Linear.E_apply,derivative_arc a ha,Finset.mul_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [complexSeries_pderiv,mul_left_comm,map_mul,h,position,← h (X i),complexSeries_X,
    euler_apply,Linear.E_apply]

theorem stationary (hz : ∀ i, constantCoeff (F i) = 0) (hn : n ≤ M) (j : ι) :
    ∑ i, Axis.derivative ψ i j * euler n (position ψ i) = 0 := by
  have h := (chain ψ hz hn (F j)).symm
  rw [read_kill,map_zero] at h
  exact h.trans (map_zero (Scalar.E n))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Cotangent
end
