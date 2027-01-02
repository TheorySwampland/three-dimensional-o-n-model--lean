module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Sequence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Detector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Border

/-! Recover the nondegenerate normalization from the given static border. No additional calibration of the vacuum row is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior

open Filter Network
open Flow.Channel (rest coefficient)
open scoped Classical InnerProductSpace Topology _root_.Ring

variable {H κ : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype κ] {t : H →L[ℝ] H}
    {f : (κ → ℝ) →L[ℝ] H} {g : H →L[ℝ] κ → ℝ} {D : (κ → ℝ) →L[ℝ] κ → ℝ}
    {e : (Fin 1 → ℝ) →L[ℝ] H} {q : ℝ}
    {N : (κ → ℝ) →L[ℝ] Fin 1 → ℝ} {k : ℕ}

local notation "W₀" => (κ ⊕ Fin 1) → ℝ
local notation "K₀" => κ → ℝ
local notation "E₀" => Fin 1 → ℝ
local notation "R₀" => rest t f g D

def normalization (v : κ → ℝ) : (K₀) →L[ℝ] E₀ :=
  ContinuousLinearMap.pi fun _ => form v

variable [CompleteSpace H] [MeasurableSpace κ]

set_option maxHeartbeats 1300000 in
theorem normalization_onto (h : Flow.Channel t f g D e q) (v : κ → ℝ)
    {M : Table.Map ((κ × κ) ⊕ (κ × Fin 1))}
    (hu : IsUnit (Flow.border (fun _ => v) M))
    (hm : ∀ i j, M (.inl (i,j)) = Flow.entry i j (Flow.Channel.sum t f g D)) :
    Function.Surjective ((normalization v).comp (g.comp e)) := by
  let L := (normalization v).comp (g.comp e)
  refine (LinearMap.injective_iff_surjective (f := (L : (E₀) →ₗ[ℝ] E₀))).mp ?_
  rw [injective_iff_map_eq_zero]
  intro y hy
  let x := g (e y)
  have hx : Flow.Channel.sum t f g D x = x :=
    congrArg (fun A : (E₀) →L[ℝ] K₀ => A y) h.solves
  have hz : Flow.border (fun _ => v) M (inject x) = 0 := by
    funext i
    cases i with
    | inl i =>
      rw [Flow.border_upper,inject_val]
      simp only [Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,mul_zero,Finset.sum_const_zero,
        add_zero,hm,← Flow.apply_eq_sum,hx,sub_self]
    | inr i =>
      rw [Flow.border_lower,inject_val]
      have hv : form v x = 0 := congrFun hy i
      rwa [form_apply] at hv
  have hi := (ContinuousLinearMap.isUnit_iff_bijective.mp hu).1
  have he : inject x = 0 := hi (hz.trans (map_zero _).symm)
  apply h.read_injective
  rw [map_zero]
  exact congrArg top he |>.trans (map_zero _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior
end
