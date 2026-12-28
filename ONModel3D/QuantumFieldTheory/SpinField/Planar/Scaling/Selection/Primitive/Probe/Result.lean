module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Probe.Origin

/-! Transverse sets can be defined by convergent equations as soon as
the two sets of equations agree on formal arcs at the origin. Dilation
invariance is needed only for the formal equations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Probe

open MvPolynomial Selection.Valuation
open UniqueCFT.Rigidity.Approx (convergent)

variable {ι β : Type} [Fintype ι]

theorem radical_of_curve_test [Finite β] {w : β → ℕ} {J : Ideal (PolynomialRing ι β)}
    (hw : ∀ i, 0 < w i) (hi : Invariant w J)
    (S : Set (MvPolynomial β (convergent ι)))
    (ht : ∀ φ : PolynomialRing ι β →ₐ[ℂ] PowerSeries ℂ,
      (∀ x, PowerSeries.constantCoeff (φ x) = origin ι β x) →
      (J ≤ RingHom.ker φ ↔ ∀ p ∈ S, φ (map (inclusion ι) p) = 0)) :
    ((J.radical.comap (map (inclusion ι))).map (map (inclusion ι))).radical = J.radical := by
  refine le_antisymm ((Ideal.radical_mono Ideal.map_comap_le).trans_eq
    (Ideal.radical_idem J)) fun x hx => ?_
  apply (radical_iff_curve hw hi.radical.analytic).mpr
  intro φ hφ hk
  refine (radical_iff_curve hw hi).mp hx φ hφ ((ht φ hφ).mpr ?_)
  intro p hp
  apply hk
  apply Ideal.mem_map_of_mem
  apply (radical_iff_curve hw hi).mpr
  exact fun ψ hψ hj => (ht ψ hψ).mp hj p hp

variable {n : ℕ} {F : ι → MvPowerSeries ι ℂ}

theorem transverse_of_curve_test (S : Set (AnalyticDirection ι n))
    (ht : ∀ φ : Direction ι n →ₐ[ℂ] PowerSeries ℂ,
      (∀ x, PowerSeries.constantCoeff (φ x) = origin ι (ι × Fin n) x) →
      ((∀ i, ∀ j ≤ n, φ (coefficientPolynomial n j (F i)) = 0) ↔
        ∀ p ∈ S, φ (map (inclusion ι) p) = 0)) :
    Transverse F n := by
  refine ⟨_,radical_of_curve_test (fun i => Nat.succ_pos i.2.val)
    (equations_invariant F n) S ?_⟩
  intro φ hφ
  rw [← ht φ hφ,equations,Ideal.span_le]
  constructor
  · exact fun h i j hj => h ⟨i,j,hj,rfl⟩
  rintro h _ ⟨i,j,hj,rfl⟩
  exact h i j hj

theorem transverse_of_directions (S : Set (AnalyticDirection ι n))
    (ht : ∀ a : MvPowerSeries ι ℂ →ₐ[ℂ] PowerSeries ℂ, IsLocalHom a →
      ∀ v : ι × Fin n → PowerSeries ℂ, (∀ i, PowerSeries.constantCoeff (v i) = 0) →
      ((∀ i, ∀ j ≤ n, eval₂Hom a.toRingHom v (coefficientPolynomial n j (F i)) = 0) ↔
        ∀ p ∈ S, eval₂Hom a.toRingHom v (map (inclusion ι) p) = 0)) :
    Transverse F n := by
  apply transverse_of_curve_test S
  intro φ hφ
  let a : MvPowerSeries ι ℂ →ₐ[ℂ] PowerSeries ℂ :=
    { φ.toRingHom.comp C with commutes' := fun c => φ.commutes c }
  let v (i : ι × Fin n) := φ (X i)
  have ha : IsLocalHom a := by
    constructor
    intro x hx
    have hc : PowerSeries.constantCoeff (a x) = MvPowerSeries.constantCoeff x := by
      change PowerSeries.constantCoeff (φ (C x)) = _
      rw [hφ]
      change MvPowerSeries.constantCoeff (eval (fun _ : ι × Fin n => 0) (C x)) = _
      rw [eval_C]
    exact MvPowerSeries.isUnit_iff_constantCoeff.mpr (hc ▸ hx.map PowerSeries.constantCoeff)
  have hv (i : ι × Fin n) : PowerSeries.constantCoeff (v i) = 0 := by
    unfold v
    rw [hφ]
    change MvPowerSeries.constantCoeff (eval (fun _ : ι × Fin n => 0) (X i)) = 0
    rw [eval_X,map_zero]
  have he : eval₂Hom a.toRingHom v = φ.toRingHom :=
    MvPolynomial.ringHom_ext (fun x => eval₂Hom_C _ _ _) (fun i => eval₂Hom_X' _ _ _)
  have h := ht a ha v hv
  rw [he] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Probe
end
