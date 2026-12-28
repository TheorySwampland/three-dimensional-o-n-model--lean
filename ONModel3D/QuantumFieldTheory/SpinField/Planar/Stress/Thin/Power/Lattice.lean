module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Power.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Motion
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! # Series comparison across an arbitrary lattice cube -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Power


open StatisticalMechanics PhaseDiagram NonGaussian

variable {Ω S T : Finset Site} {c : Site} {r : ℕ}

/-- One layer of the lattice cube, at radius exactly r. -/
def shell (c : Site) (r : ℕ) : Finset Site := move c (cubeWall r)

theorem mem_shell {x : Site} : x ∈ shell c r ↔ x ∈ move c (box r) ∧ x ∉ move c (box (r-1)) := by
  simp only [shell,mem_move_iff,cubeWall,Finset.mem_sdiff]

private theorem step {x : Site} (hr : 1 ≤ r) (hx : x ∈ move c (box (r-1))) (j : Fin 3) :
    x + Pi.single j 1 ∈ move c (box r) ∧ x - Pi.single j 1 ∈ move c (box r) := by
  have h := Pressure.step_mem_box_succ (mem_move_iff.mp hx) j
  rw [Nat.sub_add_cancel hr] at h
  rw [mem_move_iff,mem_move_iff,
    show x + Pi.single j 1 - c = x-c + Pi.single j 1 by abel,
    show x - Pi.single j 1 - c = x-c - Pi.single j 1 by abel]
  exact h

private theorem inner_subset (c : Site) (r : ℕ) :
    move c (box (r-1)) ⊆ move c (box r) := by
  intro x hx
  rw [mem_move_iff,Critical.mem_box_norm] at hx ⊢
  exact hx.trans (Nat.cast_le.mpr (Nat.sub_le _ _))

private theorem local_edge (Ω : Finset Site) (c : Site) (hr : 1 ≤ r)
    (e : ↥(XY.Current.internalBonds Ω)) :
    let g := Bridge.freeGraph NonGaussian.Threshold.betaChi_pos.le Ω
    let L := region Ω (move c (box (r-1)))
    let U := region Ω (move c (box r))
    (g.left e ∈ U ∧ g.right e ∈ U) ∨ (g.left e ∉ L ∧ g.right e ∉ L) := by
  intro g L U
  by_cases hx : e.val.1 ∈ move c (box (r-1))
  · exact .inl ⟨mem_region.mpr (inner_subset c r hx),mem_region.mpr (step hr hx e.val.2).1⟩
  by_cases hy : target e.val ∈ move c (box (r-1))
  · have hz := (step hr hy e.val.2).2
    rw [target,add_sub_cancel_right] at hz
    exact .inl ⟨mem_region.mpr hz,mem_region.mpr (inner_subset c r hy)⟩
  exact .inr ⟨mt mem_region.mp hx,mt mem_region.mp hy⟩

/-- No assumption on which part of the separating layer survives in Ω.
Each factor uses the original volume. -/
theorem wire_series (hr : 1 ≤ r)
    (hs : S ⊆ move c (box (r-1))) (ht : Disjoint (move c (box r)) T) :
    wire Ω S T ≤ wire Ω S (T ∪ shell c r) * wire Ω (S ∪ shell c r) T := by
  let L := region Ω (move c (box (r-1)))
  let U := region Ω (move c (box r))
  let F := region Ω (shell c r)
  have hLU : L ⊆ U := region_mono (inner_subset c r)
  have hu : L ∪ F = U := by
    ext x
    simp only [L,U,F,Finset.mem_union,mem_region,mem_shell]
    exact ⟨fun h => h.elim (fun hl => inner_subset c r hl) And.left,fun hx =>
      or_iff_not_imp_left.mpr fun hl => ⟨hx,hl⟩⟩
  have hv : Uᶜ ∪ F = Lᶜ := by
    ext x
    simp only [L,U,F,Finset.mem_union,Finset.mem_compl,mem_region,mem_shell]
    exact ⟨fun h => h.elim (fun hu => fun hl => hu (inner_subset c r hl)) And.right,
      fun hl => or_iff_not_imp_left.mpr fun h => ⟨not_not.mp h,hl⟩⟩
  unfold wire
  rw [region_union,region_union]
  refine series _ (L := L) (R := Uᶜ) (F := F) ?_ ?_ ?_ ?_
  · exact Finset.disjoint_left.mpr fun x hx hy => (Finset.mem_compl.mp hy) (hLU hx)
  · rw [hv]
    exact Finset.disjoint_left.mpr fun x hx hy => (Finset.mem_compl.mp hx) (region_mono hs hy)
  · rw [hu]
    exact region_disjoint ht
  · intro e
    rw [hu,hv]
    simp only [Finset.mem_compl]
    exact local_edge Ω c hr e
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Power
end
