module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Recovery.Tower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Recovery.Aligned

/-! Truncate the measured operator on its genuine window. Inactive times contribute zero, and the unshifted term of the original equation remains outside this operator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Recovery

open Filter Asymptotics Meet Network Resolve Selection.Path Selection.Path.Series
open Move
open Meet.Weight (Coeff)
open scoped Classical Topology

variable (out : Bool)
variable {P X D E : Type} [MeasurableSpace P] [DiscreteMeasurableSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ℕ} {w : ℕ → ℝ} {b m : ℕ → ℕ} {k d n : ℕ}
    {γ η ρ σ C : ℝ} {T : Line.Trace X P} {A : Family ℕ X (Table.Map (Line.Index P))}
    {K : ℕ → Table.Map (P × ℕ)}

set_option maxHeartbeats 1500000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 1536

open Finset
open Shell (jump)

def motion (w : ℕ → ℝ) (b m : ℕ → ℕ) (k d : ℕ)
    (L : Table.Map P →L[ℝ] E →L[ℝ] E) (c : ℕ → ℝ) (T : Line.Trace X P)
    (n : ℕ) : Row X E := fun s x =>
  LinearMap.pi fun t =>
    if Inside w b s t then
      ∑ j ∈ Finset.range (depth w (b s) s),
        (c j • L (traceAt T s (m s) x t j n)).toLinearMap.comp
          (LinearMap.proj (t+jump k out d j))
    else 0

variable (k d : ℕ) (L : Table.Map P →L[ℝ] E →L[ℝ] E) (c : ℕ → ℝ) (T : Line.Trace X P)
    {s : ℕ} {t : ℤ}

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem motion_in (hi : Inside w b s t) (m : ℕ → ℕ) (n : ℕ) (x : X) (u : ℤ → E) :
    motion out w b m k d L c T n s x u t =
      ∑ j ∈ Finset.range (depth w (b s) s),
        (c j • L (traceAt T s (m s) x t j n)) (u (t+jump k out d j)) := by
  rw [motion,LinearMap.pi_apply,ite_eq_left hi,LinearMap.sum_apply]
  rfl

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem motion_out (hi : ¬ Inside w b s t) (m : ℕ → ℕ) (n : ℕ) (x : X) (u : ℤ → E) :
    motion out w b m k d L c T n s x u t = 0 := by
  rw [motion,LinearMap.pi_apply,ite_eq_right hi]
  rfl

theorem motion_zero (h : Aligned l w b m ρ σ A T) (hρ : 0 < ρ) (hσ : 0 < σ) :
    ∀ᶠ s in l, ∀ x, motion out w b m k d L c T 0 s x = motion out w b m k d L c T 0 s 0 := by
  filter_upwards [h.initial hρ hσ] with s hs x
  refine LinearMap.ext fun u => funext fun t => ?_
  by_cases hi : Inside w b s t
  · rw [motion_in out _ _ _ _ _ hi,motion_in out _ _ _ _ _ hi]
    exact Finset.sum_congr rfl fun j hj => by rw [hs t j hi (Finset.mem_range.mp hj) x]
  rw [motion_out out _ _ _ _ _ hi,motion_out out _ _ _ _ _ hi]

theorem motion_graded (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    (h : Aligned l w b m ρ σ A T) (hρ : 0 < ρ) (hσ : 0 < σ) (n : ℕ) :
    Graded l D n (motion out w b m k d L c T n) := by
  intro r
  filter_upwards [h.polynomial hρ hσ n] with s hs f hf t
  by_cases hi : Inside w b s t
  · choose! a ha using fun j hj => hs t j hi hj
    choose q hq using hf
    let M := (ContinuousLinearMap.compL ℝ D E E).comp L
    refine ⟨∑ j ∈ Finset.range (depth w (b s) s), c j •
      Series.block M rfl (a j) (q (t+jump k out d j)),fun x y => ?_⟩
    change _ = motion out w b m k d L c T n s x (f x y) t
    rw [motion_in out _ _ _ _ _ hi,_root_.sum_apply,_root_.sum_apply]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [_root_.smul_apply,_root_.smul_apply,Series.block_diag,ha j (Finset.mem_range.mp hj) x]
    change c j • L _ (q _ (fun _ => x) y) = _
    rw [hq]
    rfl
  exact ⟨0,fun x y => (motion_out out k d L c T hi m n x (f x y)).symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Recovery
end
