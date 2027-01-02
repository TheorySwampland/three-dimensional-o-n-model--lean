module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Insert.Charge

/-! The static physical column factors on the right of every insertion layer. The identity also holds in rows outside the image of the long-period index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Insert

open Filter Finset Network
open Network.Flow (Frame Wide Tuning Hulled)
open Network.Flow.Joint.Change (solution)
open Network.Flow.Joint.Density (solution_rates unknown_form)
open scoped Classical Topology
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5100

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {F : Frame κ}
    {o : F.Tables} {N : Tuning κ} {r : ℕ} {V : Flow.Family → ℝ}
    (s : F.Solvable ι N r o V) {α u : Wide} {τ : ℝ}

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem grown (F : Frame κ) {o : F.Tables} (W : Flow.Family → ℝ) (b : Fin F.ends.count) (d : Bool)
    (p : Hulled) (k : Fin r) (n : ℕ) :
    (F.grown (o := o) b d).form W ((p.1,p.2,(0 : Fin 1)),n) =
      (F.grown (o := o) b d).form W ((p.1,p.2,k),n) := by
  cases d <;> rfl

theorem project_form (W : Flow.Family → ℝ) (p : Hulled) (k : Fin r) (n : ℕ) (y : ι → ℝ)
    (hy : ∀ b, (∑ i, (charge s i).form W (b,0) * y i) = (F.charge s.column rfl).form W (b,k)) :
    ∑ i, (Time.openedArm (charge s i) rfl).form W ((p.1,p.2,0),n) * y i =
      (Time.openedArm (F.charge s.column rfl) rfl).form W ((p.1,p.2,k),n) := by
  change (∑ i, (∑ b : Fin F.ends.count × Bool,
      (F.grown (o := o) b.1 b.2).form W ((p.1,p.2,(0 : Fin 1)),n) *
        (charge s i).form W (b.1,0)) * y i) =
    ∑ b : Fin F.ends.count × Bool,
      (F.grown (o := o) b.1 b.2).form W ((p.1,p.2,k),n) * (F.charge s.column rfl).form W (b.1,k)
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← hy,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [grown F W b.1 b.2 p k n,mul_assoc]

theorem projection (h : α.val ≤ u.val) (hτ : τ ∈ Set.Ioo (0:ℝ) 1)
    (hk : (1/2:ℝ) ≤ τ^F.long) :
    ∀ᶠ z in 𝓝 (F.slice o α.width), ∀ (p : Hulled) (j : ℤ) (k : Fin r),
      ∑ i, (Time.insertion (charge s i) rfl hτ hk).map (F.put o α.width z) (α,j,p.1,p.2,0) *
        Flow.entry i k (solution s u (F.widen α.val u.val z)) =
      (Time.insertion (F.charge s.column rfl) rfl hτ hk).map (F.put o α.width z) (α,j,p.1,p.2,k) := by
  have hT := Flow.Slot.put_limit o α
  filter_upwards [charge_solution s h,
    hT.eventually (eventually_all.mpr fun i => (Time.openedArm (charge s i) rfl).eval),
    hT.eventually (Time.openedArm (F.charge s.column rfl) rfl).eval] with z hz hi hr p j k
  let T := F.put o α.width z
  let t := F.octave p.2.2.val
  let y := fun i => Flow.entry i k (solution s u (F.widen α.val u.val z))
  let l := Time.back F.long t j
  let g := Time.price F.long τ t j
  let Z := (F.placed r).level α (p.1,p.2,k)
  change (∑ i, g * (Time.openedArm (charge s i) rfl).map T (α,(p.1,p.2,0),l) * y i) =
    g * (Time.openedArm (F.charge s.column rfl) rfl).map T (α,(p.1,p.2,k),l)
  simp only [mul_assoc,← Finset.mul_sum]
  refine congrArg (g * ·) (mul_right_cancel₀ (show Z ≠ 0 from (Flow.Weight.level_pos _ _ _).ne') ?_)
  rw [Finset.sum_mul]
  refine Eq.trans ?_ ((project_form s _ p k l y (fun b => hz b k)).trans
    (hr α ((p.1,p.2,k),l)).symm)
  exact Finset.sum_congr rfl fun i _ => by
    rw [mul_right_comm]
    exact congrArg (· * y i) (hi i α ((p.1,p.2,0),l))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Insert
end
