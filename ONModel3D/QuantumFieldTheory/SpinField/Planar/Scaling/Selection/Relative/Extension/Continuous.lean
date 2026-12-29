module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Extension.Bidegree

/-! Select coefficients continuously and linearly in a scalar probe.
A retraction on the space of all readings fixes continuous linear
ones. Every coefficient of a centered arc sees finitely many
monomials, so it commutes with this retraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Extension

open Module Selection.Terminal Selection.Valuation Selection.Projection
open UniqueCFT.Rigidity.Arc (Jet)

variable {ι α : Type} [Fintype ι] {F : ι → Formal ι} {T : Observation ι α}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : E → α}

def ContinuousReading (F : ι → Formal ι) (T : Observation ι α) (z : E → α) : Prop :=
  ∀ b : Arc ι, IsLocalHom b → ∀ n : ℕ,
    (∀ i, ∀ l ≤ n, PowerSeries.coeff l (b (F i)) = 0) →
    ∃ L : E →L[ℝ] ℂ, ∀ x, L x = PowerSeries.coeff n (T.lift b (z x))

private theorem finite_row (L : Dual ℂ (Dual ℂ (Formal ι))) (b : Arc ι)
    (hb : IsLocalHom b) (n : ℕ) :
    let q := (PowerSeries.coeff n).comp b.toLinearMap
    L q = q (fun d => L (MvPowerSeries.coeff d)) := by
  intro q
  let e (d : Jet.box ι n) : Dual ℂ (Formal ι) := MvPowerSeries.coeff d.val
  have hi : ⨅ d, LinearMap.ker (e d) ≤ LinearMap.ker q := by
    intro p hp
    have := readJet_local n
    have hl : IsLocalHom ((readJet n).comp b) :=
      ⟨fun x hx => isUnit_of_map_unit b x (isUnit_of_map_unit (readJet n) _ hx)⟩
    have hz := Jet.finite_reading _ hl p fun d hd => (Submodule.mem_iInf _).mp hp ⟨d,hd⟩
    exact (reduction_zero n (b p)).mp hz n le_rfl
  let p : Formal ι := fun d => L (MvPowerSeries.coeff d)
  have he : Submodule.span ℂ (Set.range e) ≤ LinearMap.ker
      (L - Dual.eval ℂ (Formal ι) p) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨d,rfl⟩
    exact sub_eq_zero.mpr rfl
  exact sub_eq_zero.mp (he (mem_span_of_iInf_ker_le_ker hi))

theorem ContinuousReading.choose (h : ContinuousReading F T z) (hj : Linear.JetReading F T) :
    ∃ p : E →ₗ[ℝ] Formal ι, (∀ d, Continuous fun x => MvPowerSeries.coeff d (p x)) ∧
      ∀ x, Agrees F T (z x) (p x) := by
  choose r hr using fun x => hj (z x)
  let e : (E →L[ℝ] ℂ) →ₗ[ℂ] (E → ℂ) :=
    { toFun := fun L => L
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨R,hR⟩ := e.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr fun _ _ h => ContinuousLinearMap.ext (congrFun h))
  let H : Dual ℂ (Formal ι) →ₗ[ℂ] (E → ℂ) :=
    { toFun := fun q x => q (r x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let W := R.comp H
  let p : E →ₗ[ℝ] Formal ι :=
    { toFun := fun x d => W (MvPowerSeries.coeff d) x
      map_add' := fun x y => MvPowerSeries.ext fun d => map_add (W (MvPowerSeries.coeff d)) x y
      map_smul' := fun c x => MvPowerSeries.ext fun d => map_smul (W (MvPowerSeries.coeff d)) c x }
  refine ⟨p,fun d => (W (MvPowerSeries.coeff d)).continuous,fun x b hb n hf => ?_⟩
  obtain ⟨A,hA⟩ := h b hb n hf
  let q := (PowerSeries.coeff n).comp b.toLinearMap
  have he : W q = A := by
    have hv : (fun y => q (r y)) = e A := funext fun y => (hr y b hb n hf).symm.trans (hA y).symm
    change R (fun y => q (r y)) = A
    rw [hv]
    exact DFunLike.congr_fun hR A
  let L : Dual ℂ (Dual ℂ (Formal ι)) :=
    { toFun := fun u => W u x
      map_add' := fun _ _ => by rw [map_add]; rfl
      map_smul' := fun _ _ => by rw [map_smul]; rfl }
  rw [← hA,← he]
  exact finite_row L b hb n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Extension
end
