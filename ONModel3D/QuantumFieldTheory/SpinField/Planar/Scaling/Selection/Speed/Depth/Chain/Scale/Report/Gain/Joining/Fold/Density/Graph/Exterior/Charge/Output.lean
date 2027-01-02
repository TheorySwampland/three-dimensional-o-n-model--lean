module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Charge.Phase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Source

/-! The upper output first collects the inner patterns and then applies the transposed measured inverse. The lower output is the negative vacuum, with the same annular functional. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Charge

open Filter MeasureTheory Network
open Network.Flow (Frame Wide Tuning Sphere Hulled)
open Time (Margin extent)
open Flow.Room (Ample)
open QFTInfra.Foundation (Point)
open Real (exp log)
open scoped Topology Classical

set_option maxHeartbeats 2400000
set_option maxRecDepth 4600
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 2048

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Frame κ} {N : Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    {δ θ : ℝ} {α u : Wide}

variable (a : Ample F N F.bound) (hf : Flow.Fit F)
    (h : Margin F δ) (s : F.Solvable ι N r o V)
local notation "D₁" => Time.density s h.unit h.arm
local notation "τ₀" => Time.discount F δ
local notation "Input" => Option (Fin F.ends.count) → ℝ
local notation "Output" => (κ ⊕ Fin 1) → ℝ
local notation "Matrix₀" => Table.Map (κ × κ)

def active (F : Frame κ) : Table.Map (κ × κ) →L[ℝ]
    (Option (Fin F.ends.count) → ℝ) →L[ℝ] (κ ⊕ Fin 1) → ℝ :=
  (ContinuousLinearMap.compL ℝ _ _ _ inject).comp
    (((ContinuousLinearMap.compL ℝ _ _ _).flip ((entrance F).comp (select F some))).comp
      (transpose.comp Flow.matrix))

def inactive (F : Frame κ) :
    (Option (Fin F.ends.count) → ℝ) →L[ℝ] (κ ⊕ Fin 1) → ℝ :=
  vacuum.comp (-(select F (fun _ : Fin 1 => none)))

omit [Nonempty κ] in
theorem active_apply (z : Matrix₀) (x : Input) :
    active F z x = Sum.elim
      (fun i => ∑ l, z (l,i) * ∑ d, F.ends.right l d * x (some d)) 0 := by
  change inject (transpose (Flow.matrix z) (entrance F (select F some x))) = _
  rw [inject_val]
  refine congrArg (fun y => Sum.elim y (0 : Fin 1 → ℝ)) (funext fun i => ?_)
  rw [Flow.apply_eq_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [transpose_entry,Flow.entry_matrix,entrance_val]
  rfl

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ] in
theorem inactive_apply (x : Input) :
    inactive F x = Sum.elim (0 : κ → ℝ) (fun _ : Fin 1 => - x none) :=
  vacuum_val _

def upperMap (α : Wide) : Table.Map (κ × κ) →L[ℝ] Table.Map Hulled →L[ℝ] Output :=
  ((ContinuousLinearMap.compL ℝ _ _ _).flip (bundle a hf h α)).comp (active F)

def lowerMap (α : Wide) : Table.Map Hulled →L[ℝ] Output :=
  (inactive F).comp (bundle a hf h α)

variable {s}
theorem values (data : s.PeriodData) (hα : α.val ≤ u.val)
    (ht : θ ∈ Set.Ioo (Time.discount F δ) 1) :
    ∀ᶠ T in 𝓝 o, (upperMap a hf h α (s.twin.sampled α T) + lowerMap a hf h α).comp
      (Term.value h s α u θ T) = source h s α u θ T := by
  filter_upwards [tail_phase a hf h data hα ht,bare_phase a hf h data hα ht] with T ht₁ ht₂
  rw [source,impulse,absence,ht₁,ht₂]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Charge
end
