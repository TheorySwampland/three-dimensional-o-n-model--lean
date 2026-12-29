module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Charge.Character
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Charge.Average.Vacuum

/-! Local charged operators acting on a cyclic vacuum are dense in each character sector. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Charge

open Set
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Modular (Cyclic)
open scoped ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Subgroup (Motion H)} {M : VonNeumannAlgebra H} {Ω : H}
    (hd : ∀ u v : D, Commute u.val v.val)
    (hcompact : ∀ x : H, IsCompact (closure (range fun u : D => u.val x)))
    (hΩ : ∀ u : D, u.val Ω = Ω) (hc : Cyclic M.commutant Ω)
    (hm : ∀ u : D, conjugate u.val M ≤ M)
    (hcy : Cyclic M Ω) {χ : Character D}

include hd hcompact hΩ hc hm hcy

theorem sector_approx {x : H} (hx : Has χ x) {ε : ℝ} (hε : 0 < ε) :
    ∃ X ∈ M, Acts χ X ∧ ‖X Ω - x‖ < ε := by
  have hdense : DenseRange (fun B : M.toStarSubalgebra => B.val Ω) := hcy
  obtain ⟨_, ⟨A, rfl⟩, hA⟩ := Metric.mem_closure_iff.mp (hdense x) ε hε
  obtain ⟨X, hX, _, hHull, hActs⟩ :=
    character_vacuum_average hd hcompact hΩ hc hm χ.property.1 χ.property.2 A.property
  refine ⟨X, hX, hActs, ?_⟩
  have hbound := characterHull_bound hHull (ContinuousLinearMap.id ℂ H) x ‖A.val Ω - x‖
    (fun u => by
      change ‖conj (χ.val u) • u.val (A.val Ω) - x‖ ≤ _
      have hfix : conj (χ.val u) • u.val x = x := by
        rw [hx u, smul_smul, character_cancel (χ.property.1 u), one_smul]
      calc
        ‖conj (χ.val u) • u.val (A.val Ω) - x‖ =
            ‖conj (χ.val u) • u.val (A.val Ω - x)‖ := by rw [map_sub, smul_sub, hfix]
        _ = ‖A.val Ω - x‖ := by
          rw [norm_smul, Complex.norm_conj, χ.property.1, one_mul, u.val.norm_map]
        _ ≤ _ := le_rfl)
  refine hbound.trans_lt ?_
  simpa only [dist_comm x, dist_eq_norm] using hA

theorem sector_dense (x : H) (hx : Has χ x) :
    x ∈ closure {y | ∃ X ∈ M, Acts χ X ∧ X Ω = y} := by
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨X, hX, hχX, hclose⟩ := sector_approx hd hcompact hΩ hc hm hcy hx hε
  exact ⟨X Ω, ⟨X, hX, hχX, rfl⟩, by simpa only [dist_comm x, dist_eq_norm] using hclose⟩

theorem sector_annihilate (Q : H →L[ℂ] H)
    (hQ : ∀ X ∈ M, Acts χ X → ∀ x, Q (X x) = 0) (x : H) (hx : Has χ x) :
    Q x = 0 := by
  have hsub : {y | ∃ X ∈ M, Acts χ X ∧ X Ω = y} ⊆ {y | Q y = 0} := by
    rintro _ ⟨X, hX, hχX, rfl⟩
    exact hQ X hX hχX Ω
  exact closure_minimal hsub (isClosed_eq Q.continuous continuous_const)
    (sector_dense hd hcompact hΩ hc hm hcy x hx)

theorem sector_nonzero {x : H} (hx : Has χ x) (hne : x ≠ 0) :
    ∃ X ∈ M, Acts χ X ∧ X ≠ 0 := by
  obtain ⟨X, hX, hχX, hclose⟩ :=
    sector_approx hd hcompact hΩ hc hm hcy hx (norm_pos_iff.mpr hne)
  refine ⟨X, hX, hχX, ?_⟩
  intro hzero
  rw [hzero, zero_apply, zero_sub, norm_neg] at hclose
  exact (lt_irrefl _) hclose

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Charge
end
