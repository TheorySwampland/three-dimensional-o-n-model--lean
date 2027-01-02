module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Compress
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Boundary.Value

/-! The signed column evaluation commutes with every static matrix in the prescribed far reply. This keeps the same tail at every shifted period. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior

open Network
open Network.Flow (Frame Wide Weight)
open Fold.Time (Flat)
open Boundary (value value_sum piece entry_piece)
open Chart.Phase (along geometric)
open scoped Classical Topology _root_.Ring

set_option maxHeartbeats 1700000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1536

variable {κ ι σ : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [Fintype σ] [MeasurableSpace σ] [DiscreteMeasurableSpace σ]
    {F : Frame κ} {o : F.Tables} {r : ℕ} {τ θ : ℝ}
    {X : F.Quantity o (ι × Fin r)}
    {M : (Fin r → ℝ) →L[ℝ] Fin r → ℝ}

theorem act_piece (h : Flat τ X) (A : F.Quantity o (σ × ι)) (hA : A.weight = Weight.one)
    (hx : X.weight = Weight.one) (u : Wide) (T : F.Tables) (n : ℤ) :
    piece τ u n ((h.act A hA hx).map T) =
      (sampled A u T).comp (piece τ u n (h.map T)) := by
  refine Flow.matrix_ext fun i j => ?_
  rw [entry_piece,act_slot,Finset.mul_sum,entries]
  exact Finset.sum_congr rfl fun b _ => by rw [entry_piece,mul_left_comm]

theorem value_act (h : Flat τ X) (A : F.Quantity o (σ × ι)) (hA : A.weight = Weight.one)
    (hx : X.weight = Weight.one) (u : Wide) (T : F.Tables)
    (ht : 0 < τ) (hθ : τ < θ) (hu : IsUnit (1+M))
    (he : ∀ i, recover θ i (charges θ (1+M)) = geometric (1+M) i) :
    value (h.act A hA hx) u θ M T = (sampled A u T).comp (value h u θ M T) := by
  ext x p
  have hs (j : ι) : HasSum (fun n => piece τ u n (h.map T) (along (1+M) n x) j)
      (value h u θ M T x j) :=
    (ContinuousLinearMap.apply ℝ ℝ x).hasSum (value_sum h u T j ht hθ hu he)
  let h' := h.act A hA hx
  have hv : HasSum (fun n => piece τ u n (h'.map T) (along (1+M) n x) p)
      (value h' u θ M T x p) :=
    (ContinuousLinearMap.apply ℝ ℝ x).hasSum (value_sum h' u T p ht hθ hu he)
  refine hv.unique ?_
  rw [ContinuousLinearMap.comp_apply,Flow.apply_eq_sum]
  refine (hasSum_sum (s := Finset.univ) fun j _ =>
    (hs j).mul_left (Flow.entry p j (sampled A u T))).congr_fun fun n => ?_
  dsimp only [h']
  rw [act_piece,ContinuousLinearMap.comp_apply,Flow.apply_eq_sum]

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Y : F.Quantity o (Fin F.ends.count × Fin r)}

set_option maxHeartbeats 3600000 in
theorem value_reply (h : Flat τ Y) (D : F.Quantity o (κ × κ))
    (K : F.Quantity o ((κ ⊕ Fin 1) × (κ ⊕ Fin 1)))
    (hD : D.weight = Weight.one) (hK : K.weight = Weight.one) (hy : Y.weight = Weight.one)
    (u : Wide) (T : F.Tables)
    (ht : 0 < τ) (hθ : τ < θ) (hu : IsUnit (1+M))
    (he : ∀ i, recover θ i (charges θ (1+M)) = geometric (1+M) i) :
    value (h.reply hD hK hy) u θ M T = (output F).comp
      ((transpose (sampled K u T)).comp (inject.comp
        ((transpose (sampled D u T)).comp ((entrance F).comp (value h u θ M T))))) := by
  erw [Flat.reply,value_act _ _ _ _ u T ht hθ hu he,value_act _ _ _ _ u T ht hθ hu he,
    value_act _ _ _ _ u T ht hθ hu he,value_act _ _ _ _ u T ht hθ hu he,
    sampled_fixed,sampled_fixed,compressed,sampled_swap]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior
end
