module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Word.Norm

/-! # Vacuum bound for an arbitrary ordered magnetic word -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone

open NonGaussian Angular
open scoped InnerProductSpace
open scoped CStarAlgebra ComplexConjugate
variable {K H : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C R : ℝ} {z t x y : ℂ}

variable {ν : Grid.Law} {a j k : Fin 3} {L : Spectrum.Layer ν a H}
    {D : Modes K C R} {π : Rep K H} {A γ η : ℝ}

omit [CompactSpace K] in
theorem Magnetic.one_le (hm : Magnetic ν A (D.heat π) L.M)
    (hν : IsFreeBoundaryState betaChi ν) (hA : 0 < A)
    (hr : Range C R γ η z) (i : Fin 2) :
    let Q := D.heat π (reserve R γ η z.im)
    ‖Q * ((magneticUnit ν R : ℂ) • L.M i) * Q‖ ≤ leg A γ η z.im :=
  hm.normalized hν hr.hR hr.hγ hr.hγ' hr.hη hr.hη' hA.le hr.hh i

theorem Range.block_le (hr : Range C R γ η z) (D : Modes K C R) (π : Rep K H)
    (hg : Gap γ η z t x y) :
    ‖D.block π (reserve R γ η z.im) z t x y‖ ≤ 1 :=
  D.norm_block_le π hr.hC hr.hR hg.space hr.hb hg.last (hr.slope hg)

private theorem vac_le (hc : Spectrum.Cut L j k D π) (s : ℕ) (F : H →L[ℂ] H) :
    ‖⟪L.vac, F L.vac⟫_ℂ‖ ≤ ‖D.heat π s * F * D.heat π s‖ := by
  let Q := D.heat π s
  have hsym : IsSelfAdjoint Q := D.heat_star π s
  have hh : ⟪L.vac,(Q * F * Q) L.vac⟫_ℂ = ⟪L.vac,F L.vac⟫_ℂ := by
    change ⟪L.vac, Q (F (Q L.vac))⟫_ℂ = _
    have he : ⟪Q L.vac,F (Q L.vac)⟫_ℂ = ⟪L.vac,Q (F (Q L.vac))⟫_ℂ :=
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsym) _ _
    rw [← he, show Q L.vac = L.vac from hc.heat_vac s]
  rw [← hh]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [L.vac_norm, one_mul]
  simpa only [L.vac_norm,mul_one] using (Q*F*Q).le_opNorm L.vac

theorem Magnetic.chain_le {α : Type*} (hm : Magnetic ν A (D.heat π) L.M)
    (hν : IsFreeBoundaryState betaChi ν) (hA : 0 < A)
    (hc : Spectrum.Cut L j k D π) (hr : Range C R γ η z)
    (l : α → Fin 2) {t x y : α → α → ℂ} {p : List α}
    (hp : p.Pairwise (fun u v => Gap γ η z (t u v) (x u v) (y u v))) :
    ‖⟪L.vac, chain (fun i => (magneticUnit ν R : ℂ) • L.M (l i))
      (fun u v => D.transfer π z (t u v) (x u v) (y u v)) p L.vac⟫_ℂ‖ ≤
      leg A γ η z.im ^ p.length := by
  by_cases hp' : p = []
  · subst p
    simp [inner_self_eq_norm_sq_to_K, L.vac_norm]
  let s := reserve R γ η z.im
  let Q := D.heat π s
  let T := fun u v => D.block π s z (t u v) (x u v) (y u v)
  let F := fun i => (magneticUnit ν R : ℂ) • L.M (l i)
  have he : (fun u v => D.transfer π z (t u v) (x u v) (y u v)) =
      fun u v => Q * T u v * Q := by
    funext u v
    exact D.split π s z _ _ _
  rw [he]
  refine (vac_le hc s _).trans ?_
  rw [chain_compress F T Q hp']
  exact chain_norm hp' (hr.leg_nonneg hA.le) (fun i _ => hm.one_le hν hA hr (l i))
    (hp.imp (fun hg => hr.block_le D π hg))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone
end
