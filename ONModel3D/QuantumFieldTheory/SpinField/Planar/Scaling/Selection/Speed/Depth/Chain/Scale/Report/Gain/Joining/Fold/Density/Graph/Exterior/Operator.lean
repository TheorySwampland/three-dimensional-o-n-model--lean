module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Bare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Act

/-! At every sufficiently close measured sheet the sampled inverse agrees entry by entry with the inverse of the actual bordered operator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior

open Filter Network
open Network.Flow (Frame Wide Tuning Symbol Weight)
open Fold.Time (Margin Flat)
open scoped Classical Topology _root_.Ring

variable {ι κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Frame κ} {N : Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    {α u : Wide} {δ θ : ℝ}
local notation "W₀" => (κ ⊕ Fin 1) → ℝ
local notation "G₀" => Fin r → ℝ
local notation "U₀" => Fin F.ends.count → ℝ
local notation "M₀" => (Fin r → ℝ) →L[ℝ] Fin r → ℝ

variable (s : F.Solvable ι N r o V)

def raw : F.Quantity o ((κ × κ) ⊕ (κ × Fin 1)) :=
  (F.propagator s.ladder rfl (F.flat o) rfl).elim (F.hollowed o) rfl rfl

def system (α : Wide) (T : F.Tables) : (W₀) →L[ℝ] W₀ :=
  transpose (Flow.border (fun _ : Fin 1 => N.vacuum) ((raw s).sampled α T))

theorem system_analytic (α : Wide) : AnalyticAt ℝ (system s α) o :=
  ((transpose (κ := κ ⊕ Fin 1) (ι := κ ⊕ Fin 1)).analyticAt _).comp
    ((analyticAt_const (v := Flow.borderBase (fun _ : Fin 1 => N.vacuum))).add (((Flow.borderLinear κ 1).analyticAt _).comp
      ((raw s).analytic_sampled α)))

theorem system_unit (α : Wide) : IsUnit (system s α o) := by
  apply transpose_unit
  erw [Symbol.sampled_base (raw s) rfl s.steady,raw,Symbol.elim_form]
  exact s.empty

set_option maxHeartbeats 1800000 in
theorem inverse_near (α : Wide) :
    ∀ᶠ T in 𝓝 o, transpose (sampled (inverseSymbol s) α T) = (system s α T)⁻¹ʳ := by
  let S := fun T => Flow.border (fun _ : Fin 1 => N.vacuum) ((raw s).sampled α T)
  have ha : AnalyticAt ℝ S o :=
    analyticAt_const.add (((Flow.borderLinear κ 1).analyticAt _).comp ((raw s).analytic_sampled α))
  have hu : IsUnit (S o) := by
    unfold S
    erw [Symbol.sampled_base (raw s) rfl s.steady,raw,Symbol.elim_form]
    exact s.empty
  have he : ∀ᶠ T in 𝓝 o, IsUnit (S T) := ha.continuousAt (Units.isOpen.mem_nhds hu)
  filter_upwards [(inverseSymbol s).sampled_eq rfl,(raw s).sampled_eq rfl,he]
    with T hi hs hT
  change transpose (sampled (inverseSymbol s) α T) = (transpose (S T))⁻¹ʳ
  rw [transpose_inverse hT]
  refine congrArg transpose (Flow.matrix_ext fun i j => ?_)
  dsimp only [sampled,S]
  erw [Flow.entry_matrix,hi α,Flow.bounded_finite,hs α,inverseSymbol,Symbol.bordered,Symbol.through_form]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior
end
