module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Ordinary.Repeat

/-! Reassemble all residue classes of a weighted period array by bounded linear maps. Each two-sided comparison will be performed once on a whole half-array. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Period

open Filter Finset Meet Selection.Path Selection.Path.Series Network
open Lag.Ordinary
open scoped Topology

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {l : Filter ℕ} {w : ℕ → ℝ}
    {v : Family ℕ X X} {P Q : Family ℕ X (Flow.Seq E)}
    {D : ℕ → Family ℕ X E}

def pick (k d : ℕ) (p : Flow.Seq E) (i : ℕ) :=
  if i%k = d then p (i/k) else 0

omit [NormedSpace ℝ E] in
theorem pick_bound (k d : ℕ) (p : Flow.Seq E) (i : ℕ) : ‖pick k d p i‖ ≤ ‖p‖ := by
  unfold pick
  split
  · exact p.norm_apply _
  rw [norm_zero]
  exact norm_nonneg _

def splice (k d : ℕ) : Flow.Seq E →L[ℝ] Flow.Seq E :=
  LinearMap.mkContinuous
    ⟨⟨fun p => Flow.Seq.of (pick k d p) ‖p‖ (pick_bound k d p),
      fun p q => Flow.Seq.ext fun i => by
        change pick k d (p+q) i = pick k d p i + pick k d q i
        unfold pick
        split
        · rfl
        exact (zero_add _).symm⟩,
      fun c p => Flow.Seq.ext fun i => by
        change pick k d (c • p) i = c • pick k d p i
        unfold pick
        split
        · rfl
        exact (smul_zero _).symm⟩ 1 fun p => by
      rw [one_mul]
      exact Flow.Seq.norm_of (norm_nonneg _) (pick_bound k d p)

def part (k d : ℕ) : Flow.Seq E →L[ℝ] Flow.Seq E :=
  (splice k d).comp (stride k d)

theorem part_apply (k d : ℕ) (p : Flow.Seq E) (i : ℕ) :
    part k d p i = if i%k = d then stride k d p (i/k) else 0 := rfl

theorem assemble (hk : k ≠ 0) :
    (∑ d ∈ range k, part k d : Flow.Seq E →L[ℝ] Flow.Seq E) = ContinuousLinearMap.id ℝ _ := by
  ext1 p
  refine Flow.Seq.ext fun i => ?_
  have hi := Nat.mod_lt i (Nat.pos_of_ne_zero hk)
  rw [_root_.sum_apply]
  change Flow.Seq.eval i (∑ d ∈ range k, part k d p) = p i
  rw [map_sum,sum_eq_single_of_mem (i%k) (mem_range.mpr hi)]
  · change part k (i%k) p i = _
    rw [part_apply,ite_eq_left rfl,stride_apply,gain,ite_eq_right hi.ne,one_smul,
      Nat.mul_comm (i/k),Nat.div_add_mod]
  intro d _ hd
  change part k d p i = 0
  rw [part_apply,ite_eq_right (Ne.symm hd)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Period
end
