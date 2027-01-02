module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Transpose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Segment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Sampled
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Far

/-! The physical row, the normalized vacuum row, and the actual entrance and exit maps of the far system. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior

open Network
open Network.Flow (Frame Hulled)
open scoped Classical

variable {κ : Type} [Fintype κ]
local notation "W₀" => (κ ⊕ Fin 1) → ℝ

def top : (W₀) →L[ℝ] κ → ℝ :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (.inl i)

def inject : (κ → ℝ) →L[ℝ] W₀ :=
  ContinuousLinearMap.pi (Sum.elim (fun i => ContinuousLinearMap.proj i) (fun _ => 0))

def vacuum : (Fin 1 → ℝ) →L[ℝ] W₀ :=
  ContinuousLinearMap.pi (Sum.elim (fun _ => 0) (fun i => ContinuousLinearMap.proj i))

omit [Fintype κ] in
theorem inject_val (x : κ → ℝ) : inject x = Sum.elim x 0 := by
  funext i
  cases i <;> rfl

omit [Fintype κ] in
theorem vacuum_val (x : Fin 1 → ℝ) : vacuum (κ := κ) x = Sum.elim (0 : κ → ℝ) x := by
  funext i
  cases i <;> rfl

def embed : ((κ → ℝ) →L[ℝ] κ → ℝ) →L[ℝ] (W₀) →L[ℝ] W₀ :=
  (ContinuousLinearMap.compL ℝ _ _ _ inject).comp
    ((ContinuousLinearMap.compL ℝ _ _ _).flip top)

def bridge : ((κ → ℝ) →L[ℝ] κ → ℝ) →L[ℝ] (W₀) →L[ℝ] W₀ :=
  embed.comp transpose

theorem bridge_val (A : (κ → ℝ) →L[ℝ] κ → ℝ) (x : W₀) :
    bridge A x = Sum.elim (fun i => ∑ j, Flow.entry j i A * x (.inl j)) 0 := by
  change inject (transpose A (top x)) = _
  rw [inject_val]
  refine congrArg (fun y => Sum.elim y (0 : Fin 1 → ℝ)) (funext fun i => ?_)
  rw [Flow.apply_eq_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [transpose_entry]; rfl

variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ] (F : Frame κ)

def entrance : (Fin F.ends.count → ℝ) →L[ℝ] κ → ℝ :=
  Flow.matrix (Flow.bounded fun p => F.ends.right p.1 p.2)

def exit : (κ → ℝ) →L[ℝ] Fin F.ends.count → ℝ :=
  Flow.matrix (Flow.bounded fun p => F.ends.left p.2 p.1)

def output : (W₀) →L[ℝ] Fin F.ends.count → ℝ := (exit F).comp top

theorem entrance_val (x : Fin F.ends.count → ℝ) (i : κ) :
    entrance F x i = ∑ j, F.ends.right i j * x j := by
  rw [entrance,Flow.apply_eq_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [Flow.entry_matrix,Flow.bounded_finite]

theorem exit_val (x : κ → ℝ) (i : Fin F.ends.count) :
    exit F x i = ∑ j, F.ends.left j i * x j := by
  rw [exit,Flow.apply_eq_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [Flow.entry_matrix,Flow.bounded_finite]

theorem output_val (x : W₀) (i : Fin F.ends.count) :
    output F x i = ∑ j, F.ends.left j i * x (.inl j) :=
  exit_val F (top x) i

def empty (i : Fin F.ends.count) : Table.Map Hulled →L[ℝ] (W₀) →L[ℝ] W₀ :=
  (Table.eval (Flow.vacant,Frame.unit)).smulRight
    (-∑ j, F.ends.left j i • Flow.cell (.inr (0 : Fin 1)) (.inl j))

omit [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem empty_val (i : Fin F.ends.count) (X : Table.Map Hulled) (x : W₀) :
    empty F i X x = Sum.elim (0 : κ → ℝ)
      (fun _ => -(X (Flow.vacant,Frame.unit) * ∑ j, F.ends.left j i * x (.inl j))) := by
  funext k
  cases k with
  | inl j =>
    simp [empty,Flow.cell_apply]
  | inr j =>
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    simp [empty,Flow.cell_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior
end
