module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Local.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Local.Tail

/-! Actual bounded magnetic cylinders and their scalar multiples
are prepared by bounded physical observations of the time-zero spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Embedding.Local

open Critical Scaling Strong Filter MeasureTheory
open Scaling.Equator.Loop.Time
open Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open NonGaussian (betaChi)
open UniqueCFT.Entropy.Kosaki (complexVector)
open Strong.Exterior (Cylinder)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
variable [IsProbabilityMeasure ρ] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {μ : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Light.Index} (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

theorem unit {X : Field 2 → ℝ} (hy : Cylinder Set.univ X) (hb : ∀ ω, |X ω| ≤ 1)
    {x : Lp ℝ 2 μ.toMeasure} (hx : ⇑x =ᵐ[μ.toMeasure] X) :
    magnetic r hν hS ha hl hn hu hv ht he (project μ (complexVector x)) ∈
      Light.Plane.physical hν hv (ht.mono_left hu) := by
  have hw : ⇑((Transport.record μ.toMeasure zeroRecord_le).starProjection x) =ᵐ[μ.toMeasure]
      μ.toMeasure[X | zeroRecord] :=
    (Selection.Letter.Packet.Field.Plane.Projection.represents zeroRecord_le x).trans
      (condExp_congr_ae hx)
  have hz : ⇑(project μ (complexVector x)).val =ᵐ[μ.toMeasure] fun ω =>
      ((μ.toMeasure[X | zeroRecord]) ω : ℂ) := by
    change ⇑((subspace μ.toMeasure zeroRecord_le).starProjection (complexVector x)) =ᵐ[μ.toMeasure] _
    rw [projection_real]
    exact (Complex.ofRealCLM.coeFn_compLp' _).trans (hw.fun_comp Complex.ofRealCLM)

  exact by_predictions r hν hS ha hl hn hu hv ht he _ hz
    (Y := fun n => X ∘ Mesh.field S z (a n))
    (fun n => hy.continuous.measurable.comp (r.measurable n)) (fun _ _ => hb _)
    ((r.plane hν hS ha hl hn).project (hy.memLp _)
      (fun n => hy.memLp_comp ν.toMeasure (r.measurable n)) (r.square hy))
    (fun _ hε => prediction_tail hν hS ht he hy hb hε)

theorem cylinder (x : Lp ℝ 2 μ.toMeasure) (hx : x ∈ Transport.tests μ) :
    magnetic r hν hS ha hl hn hu hv ht he (project μ (complexVector x)) ∈
      Light.Plane.physical hν hv (ht.mono_left hu) := by
  obtain ⟨X,hX,hx⟩ := hx
  obtain ⟨c,hc,hb⟩ := hX.bounded
  let Y := fun ω => c⁻¹ * X ω
  have hy : Cylinder Set.univ Y := by
    obtain ⟨s,F,rfl⟩ := hX
    exact ⟨s,c⁻¹ • F,rfl⟩
  have hY (ω) : |Y ω| ≤ 1 := by
    unfold Y
    rw [abs_mul,abs_of_pos (inv_pos.mpr hc)]
    exact (inv_mul_le_iff₀ hc).mpr ((Real.norm_eq_abs _).symm.trans_le
      ((hb ω).trans_eq (mul_one _).symm))
  let y := c⁻¹ • x
  have hey : ⇑y =ᵐ[μ.toMeasure] Y := by
    filter_upwards [Lp.coeFn_smul c⁻¹ x,hx] with ω ha he
    change (c⁻¹ • x) ω = _
    rw [ha,Pi.smul_apply,he]
    rfl

  have hxy : complexVector x = (c : ℂ) • complexVector y := by
    apply Lp.ext
    filter_upwards [Complex.ofRealCLM.coeFn_compLp x,
      Lp.coeFn_smul (c : ℂ) (complexVector y),Complex.ofRealCLM.coeFn_compLp y,
      hx,hey] with ω e₁ e₂ e₃ e₄ e₅
    simp only [complexVector,e₁,e₂,e₃,e₄,e₅,Pi.smul_apply,Complex.ofRealCLM_apply,
      smul_eq_mul,Y,← Complex.ofReal_mul,mul_inv_cancel_left₀ hc.ne']
  rw [hxy,map_smul,map_smul]
  exact Submodule.smul_mem _ _ (unit r hν hS ha hl hn hu hv ht he hy hY hey)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Embedding.Local
end
