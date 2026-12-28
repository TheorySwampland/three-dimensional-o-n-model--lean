module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Linear.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Marker

/-! A common scalar observation on each finite stationary quotient
supplies a representative on all approximately stationary jets.
Real and imaginary parts are read on the same quotient. No transition
maps between observations chosen at different cutoffs are prescribed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

open Terminal Selection.Valuation
open UniqueCFT.Rigidity.Arc (Jet complexSeries QuotientRing linear_compact)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing

variable {ι α : Type} [Fintype ι] {F : ι → MvPowerSeries ι ℝ} {T : Observation ι α}

def QuotientReading (F : ι → MvPowerSeries ι ℝ) (T : Observation ι α) : Prop :=
  ∀ z N, ∃ M ≥ N, ∃ x y : QuotientRing ι F M,
    ∀ n, ∀ hn : n ≤ M, ∀ b : Arc ι, IsLocalHom b →
      ∀ hl : IsLocalHom ((readJet n).comp b),
      ∀ hf : ∀ i, ((readJet n).comp b) (complexSeries ι (F i)) = 0,
      reduction n (T.lift b z) =
        arc F M ((readJet n).comp b) hn hl hf x +
        algebraMap ℂ (Jet ℂ n) Complex.I * arc F M ((readJet n).comp b) hn hl hf y

private def fromCoefficient : ((ι →₀ ℕ) → ℂ) →ₗ[ℂ] MvPowerSeries ι ℂ where
  toFun x i := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem QuotientReading.jets (h : QuotientReading F T) :
    Linear.JetReading (fun i => complexSeries ι (F i)) T := by
  intro z
  let J := {j : ℕ × Arc ι // IsLocalHom j.2 ∧
    ∀ i, ((readJet j.1).comp j.2) (complexSeries ι (F i)) = 0}
  let n (j : J) := j.val.1
  let b (j : J) := j.val.2
  let u (j : J) := (readJet (n j)).comp (b j)
  have hl (j : J) : IsLocalHom (u j) := by
    have := j.property.1
    have := readJet_local (n j)
    exact ⟨fun x hx => isUnit_of_map_unit j.val.2 x (isUnit_of_map_unit (readJet (n j)) _ hx)⟩
  let L (j : J) := (u j).toLinearMap.comp fromCoefficient
  let v (j : J) := reduction (n j) (T.lift (b j) z)
  have hs (j : J) : ∃ s : Finset (ι →₀ ℕ), ∀ x : (ι →₀ ℕ) → ℂ,
      (∀ i ∈ s, x i = 0) → L j x = 0 :=
    ⟨Jet.box ι (n j),fun x hx => Jet.finite_reading (u j) (hl j) (fromCoefficient x) hx⟩
  have hc (s : Finset J) : ∃ x : (ι →₀ ℕ) → ℂ, ∀ j ∈ s, L j x = v j := by
    obtain ⟨M,hM,x,y,he⟩ := h z (s.sup n)
    let p := complexLift F M x + algebraMap ℂ (MvPowerSeries ι ℂ) Complex.I * complexLift F M y
    refine ⟨fun d => MvPowerSeries.coeff d p,fun j hj => ?_⟩
    have hm := (Finset.le_sup (f := n) hj).trans hM
    change u j p = _
    unfold p
    rw [map_add,map_mul,(u j).commutes,arc_lift F M (u j) hm (hl j) j.property.2,
      arc_lift F M (u j) hm (hl j) j.property.2]
    exact (he _ hm (b j) j.property.1 (hl j) j.property.2).symm
  obtain ⟨x,hx⟩ := linear_compact (J := J) (V := fun j => Jet ℂ (n j)) L v hs hc
  refine ⟨fromCoefficient x,fun a ha m hf => ?_⟩
  let j : J := ⟨(m,a),ha,fun i => (reduction_zero _ _).mpr (hf i)⟩
  have he : reduction m (a (fromCoefficient x)) = reduction m (T.lift a z) := hx j
  rw [← sub_eq_zero,← map_sub,reduction_zero] at he
  have hi := he m le_rfl
  rw [map_sub,sub_eq_zero] at hi
  exact hi.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection
end
