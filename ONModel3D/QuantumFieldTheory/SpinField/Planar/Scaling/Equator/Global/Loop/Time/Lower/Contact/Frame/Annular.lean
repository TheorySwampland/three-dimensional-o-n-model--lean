module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Coordinates.Algebra
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Frame.Inside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Frame.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Frame.Rotation

/-! A rank-one phase across the annulus splits into two one-sided multipliers. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame

open MeasureTheory
open UniqueCFT.Geometry.Wedge
open Recovery.Plane.Arm.Product

variable {C X H E : Type*} [MeasurableSpace C] [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {q : Chart (Fin 2) C X} {Ω : H} {j : E →ₗᵢ[ℂ] H}

/-- The phase ratio identity confines the action of the motion to the larger local algebra. -/
theorem annular (e : Coordinates q Ω j) (A B : VonNeumannAlgebra H) (hAB : A ≤ B)
    (hA : ∀ s hs, e.U.conjStarAlgEquiv (q.side 1 s hs) ∈ A.commutant)
    (hB : ∀ s hs, e.U.conjStarAlgEquiv (q.side 0 s hs) ∈ B)
    {F : C × (Fin 2 → X) → Circle} {u : Motion H} (hF : Measurable F) (hu : u = rotate e.U F hF)
    (h : ∀ᵐ c ∂q.base, ∀ᵐ a ∂q.slot 0 c, ∀ᵐ a' ∂q.slot 0 c,
      ∀ᵐ b ∂q.slot 1 c, ∀ᵐ b' ∂q.slot 1 c,
      F (c,![a,b]) * (F (c,![a',b]))⁻¹ =
        F (c,![a,b']) * (F (c,![a',b']))⁻¹) :
    conjugate u A ≤ B := by
  let ξ := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => X)
  let read (p : C × X × X) := F (p.1, ξ.symm p.2)
  have hread : Measurable read := hF.comp (measurable_fst.prodMk (ξ.symm.measurable.comp measurable_snd))
  obtain ⟨v,w,hv,hw,hs⟩ := rank_one q.base (q.slot 0) (q.slot 1) hread h
  let v₀ (p : C × (Fin 2 → X)) := v (p.1, p.2 0)
  let w₀ (p : C × (Fin 2 → X)) := w (p.1, p.2 1)
  have hv₀ : Measurable v₀ :=
    hv.comp (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))
  have hw₀ : Measurable w₀ :=
    hw.comp (measurable_fst.prodMk ((measurable_pi_apply 1).comp measurable_snd))
  have he : F =ᵐ[q.law] fun p => v₀ p * w₀ p := by
    apply (q.law_ae (measurableSet_eq_fun hF (hv₀.mul hw₀))).mpr
    filter_upwards [hs] with c hc
    have hm : MeasurableSet {z : X × X | read (c,z) = v (c,z.1) * w (c,z.2)} :=
      measurableSet_eq_fun (hread.comp (measurable_const.prodMk measurable_id))
        ((hv.comp (measurable_const.prodMk measurable_fst)).mul
          (hw.comp (measurable_const.prodMk measurable_snd)))
    have hp := (measurePreserving_piFinTwo (fun i => q.slot i c)).quasiMeasurePreserving.ae
      ((Measure.ae_prod_iff_ae_ae hm).mpr hc)
    filter_upwards [hp] with x hx
    change read (c, ξ x) = v (c,x 0) * w (c,x 1) at hx
    change F (c,x) = v (c,x 0) * w (c,x 1)
    simpa only [read, MeasurableEquiv.symm_apply_apply] using hx
  have hvB : (rotate e.U v₀ hv₀).toLinearIsometry.toContinuousLinearMap ∈ B := by
    rw [rotate_conj]
    exact e.localized B 0 hB (fun p => (v p : ℂ)) (Circle.measurable_coe.comp hv)
      ⟨1, fun _ => by simp⟩
  have hwA : (rotate e.U w₀ hw₀).toLinearIsometry.toContinuousLinearMap ∈ A.commutant := by
    rw [rotate_conj]
    exact e.localized A.commutant 1 hA (fun p => (w p : ℂ)) (Circle.measurable_coe.comp hw)
      ⟨1, fun _ => by simp⟩
  exact localized (hu.trans ((rotate_congr e.U F _ hF (hv₀.mul hw₀) he).trans
    (rotate_mul e.U v₀ w₀ hv₀ hw₀))) hAB hvB hwA

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame
end
