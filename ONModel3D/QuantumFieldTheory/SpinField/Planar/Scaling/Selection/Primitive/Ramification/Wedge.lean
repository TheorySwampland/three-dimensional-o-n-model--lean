module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Ramification.Congruence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Ramification.Family

/-! A single ramification of the distinguished variable and sufficiently
high common order for every transverse variable give all formal roots
over a wedge, provided the polynomial is separable along the axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Ramification

open IsLocalRing Selection.Projection Polynomial

variable {β : Type} [Fintype β]

theorem split_wedge (p : Polynomial (Formal (Option β))) (hp : p.Monic)
    (hs : ((p.map (base β).toRingHom).map (algebraMap Disc (FractionRing Disc))).Separable) :
    ∃ (e : ℕ) (he : 0 < e) (M : ℕ) (z : Fin p.natDegree → Formal (Option β)),
      Function.Injective z ∧ ∀ i,
        p.eval₂ (monomialTarget (axis e M) (axis_nonzero e M he)).toRingHom (z i) = 0 := by
  classical
  let S := Formal (Option β)
  let t : S := MvPowerSeries.X none
  let j := (includeAxis β).toRingHom
  have hj : Function.Injective j := MvPowerSeries.rename_injective
    (⟨fun _ : Unit => (none : Option β),fun _ _ _ => Subsingleton.elim _ _⟩)
  have ht : t ∈ maximalIdeal S :=
    (UniqueCFT.Rigidity.Approx.maximal_iff _).mpr (MvPowerSeries.constantCoeff_X _)
  have hne : t ≠ 0 := by
    rw [show t = j PowerSeries.X from includeAxis_X.symm]
    exact (map_ne_zero_iff j hj).mpr PowerSeries.X_ne_zero
  have : IsDomain S := NoZeroDivisors.to_isDomain _
  have : IsAdicComplete (maximalIdeal S) S := UniqueCFT.Rigidity.Approx.formal_complete _ _
  obtain ⟨e,he,g,hg,r,hr,hz⟩ := split_axis _ (hp.map _) hs
  let w := j.comp (g.toRingHom.comp (base β).toRingHom)
  have hid (b : Polynomial S) (i) :
      (b.map w).eval (j (r i)) = j ((b.map (base β).toRingHom).eval₂ g.toRingHom (r i)) := by
    rw [eval₂_map,hom_eval₂,eval_map]
  have hr0 (i) : (p.map w).eval (j (r i)) = 0 := by rw [hid,(hz i).1,map_zero]
  have hu (i) : ∃ k : ℕ, ∃ u : Sˣ, (p.map w).derivative.eval (j (r i)) = t^k * u := by
    obtain ⟨k,u,h⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (hz i).2 PowerSeries.irreducible_X
    rw [derivative_map] at h
    refine ⟨k,Units.map j u,?_⟩
    rw [derivative_map,hid,h,map_mul,map_pow,mul_comm]
    rw [show j PowerSeries.X = t from includeAxis_X]
    rfl
  choose k hk using hu
  let M := 2 * Finset.univ.sup k + 1
  have hM (i) : 2*k i+1 ≤ M := Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Finset.le_sup (f := k) (Finset.mem_univ i))) _
  let v := (monomialTarget (β := Option β) (axis e M) (axis_nonzero e M he)).toRingHom
  have hc (b : S) : t^M ∣ v b - w b := axis_congruence he M g hg b
  obtain ⟨z,hjz,hzs⟩ := lift_family ht hne (p.map w) (p.map v) (fun i => j (r i))
    (hj.comp hr) hr0 k hk M hM (map_difference hc p) (by
      rw [derivative_map,derivative_map]
      exact map_difference hc p.derivative)
  refine ⟨e,he,M,?_⟩
  have hd : (p.map (base β).toRingHom).natDegree = p.natDegree := hp.natDegree_map _
  rw [← hd]
  refine ⟨z,hjz,fun i => ?_⟩
  exact (eval_map _ _).symm.trans (hzs i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Ramification
end
