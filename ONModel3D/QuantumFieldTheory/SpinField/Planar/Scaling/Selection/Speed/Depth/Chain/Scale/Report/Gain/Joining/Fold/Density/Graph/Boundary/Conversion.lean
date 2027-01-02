module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Boundary.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Boundary.Anchor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Value

/-! Pass to one color of the actual matrix action. At every signed time the two extra point slots are absent from the source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Boundary

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1536

open Filter Network
open Network.Flow (Frame Wide Weight Symbol)
open Fold.Time
open Density.Graph.Exterior (sampled act_slot sampled_entry value_act)
open Chart.Phase (geometric)
open scoped Classical Topology _root_.Ring

variable {κ ι σ : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [Fintype σ] [MeasurableSpace σ] [DiscreteMeasurableSpace σ]
    {F : Frame κ} {o : F.Tables} {r : ℕ} {τ θ : ℝ}
    {X : F.Quantity o (ι × Fin 2 × Fin r)}
    {M : (Fin r → ℝ) →L[ℝ] Fin r → ℝ}

theorem color_act_map (h : Flat τ X) (A : F.Quantity o (σ × ι))
    (hA : A.weight = Weight.one) (hx : X.weight = Weight.one) (c : Fin 2) (T : F.Tables) :
    (color (h.act A hA hx) c).map T =
    ((color h c).act A hA (Symbol.pull_one hx _ _)).map T := by
  refine Table.ext fun ⟨u,n,i,j⟩ => ?_
  rw [color_apply,act_slot,← Table.eval_apply]
  dsimp only [Flat.act,Timed.added]
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sampled_entry]
  change Time.repeatAt _ ((A.pull (fun q : σ × Fin 2 × Fin r => (q.1,b)) .of_discrete).map T)
    (u,n,i,c,j) * (1 * h.map T (u,n,b,c,j)) = A.map T (u,i,b) * (1 * h.map T (u,n,b,c,j))
  rw [Time.repeat_apply,one_mul]
  exact congrArg (· * h.map T (u,n,b,c,j)) (one_mul _)

theorem color_act_value (h : Flat τ X) (A : F.Quantity o (σ × ι))
    (hA : A.weight = Weight.one) (hx : X.weight = Weight.one)
    (c : Fin 2) (u : Wide) (T : F.Tables) (ht : 0 < τ) (hθ : τ < θ) (hu : IsUnit (1+M))
    (he : ∀ i, recover θ i (charges θ (1+M)) = geometric (1+M) i) :
    value (color (h.act A hA hx) c) u θ M T =
      (sampled A u T).comp (value (color h c) u θ M T) := by
  rw [← value_act (color h c) A hA (Symbol.pull_one hx _ _) u T ht hθ hu he]
  refine ContinuousLinearMap.ext fun x => funext fun i => ?_
  have hs := (ContinuousLinearMap.apply ℝ ℝ x).hasSum
    (value_sum (color (h.act A hA hx) c) u T i ht hθ hu he)
  have ht' := (ContinuousLinearMap.apply ℝ ℝ x).hasSum
    (value_sum ((color h c).act A hA (Symbol.pull_one hx _ _)) u T i ht hθ hu he)
  rw [color_act_map] at hs
  exact hs.unique ht'

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]

omit [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem inject_entry (A : ((κ ⊕ Fin 2) → ℝ) →L[ℝ] (κ ⊕ Fin 2) → ℝ)
    (i : κ ⊕ Fin 2) (j : κ) :
    Flow.entry i j (A.comp inject) = Flow.entry i (.inl j) A := by
  rw [Flow.entry_apply,Flow.entry_apply,ContinuousLinearMap.comp_apply,inject_val]
  refine congrArg (fun y => A y i) ?_
  funext k
  cases k <;> simp [Pi.single_apply]

theorem actual_block (A : F.Quantity o ((κ ⊕ Fin 2) × (κ ⊕ Fin 2))) (u : Wide)
    (T : F.Tables) :
    sampled (A.pull (fun p : (κ ⊕ Fin 2) × κ => (p.1,.inl p.2)) .of_discrete) u T =
      (sampled A u T).comp inject := by
  refine Flow.matrix_ext fun i j => ?_
  rw [sampled_entry,inject_entry,sampled_entry]
  exact one_mul _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Boundary
end
