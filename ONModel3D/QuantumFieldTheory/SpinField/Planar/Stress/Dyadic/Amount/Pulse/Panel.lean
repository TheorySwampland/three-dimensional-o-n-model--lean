module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Dual.Sides
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Penalty

/-! The white rows use only the remote true fields used by the two one-sided tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ProbabilityTheory ENNReal

open StatisticalMechanics Critical NonGaussian Posterior
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.PhaseDiagram.XY.Current (localKL)

open Height.Distance
open Block (innerRows outerRows centralBox distantBox width tile center)
open scoped Classical

namespace Cell

variable {I : Type} [Fintype I] {N : Nets} {ν : Grid.Law} {r : ℕ} {ω : Nets.Sample}
    {b : Bool} {j : I → Nets.Label} {A : Finset I} {c v : Site} {L : ℕ}
    {x : Profile}

omit [Fintype I] in
theorem in_footprint (p : Row N r ω j A) :
    site N r ω j A p ∈ N.footprint r ω (j p.1.val) := by
  obtain ⟨hz,he⟩ := mem_sites.mp p.2.property
  exact Block.owner_mem (N := N) (ω := ω) (j := j) (A := A) (i := p.1.val)
    (Block.mem_owners.mpr ⟨p.1.property,he⟩) hz

private theorem in_seven (c : Site) (L : ℕ) (v : Site) :
    Block.ball c L v 4 ⊆ move (center c L v) (box (7*width L)) :=
  Finset.map_subset_map.mpr (Cut.box_subset (by unfold width; omega))

theorem ring_distant (c : Site) (L : ℕ) (v : Site) : Block.ring c L v ⊆ distantBox c L v := by
  have hs : ⌊(8:ℝ)/5*width L⌋₊ ≤ 3 * width L + L := by
    refine Nat.floor_le_of_le ?_
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) (width L),Nat.cast_nonneg (α := ℝ) L]

  exact Finset.sdiff_subset_sdiff (in_seven c L v)
    (Finset.map_subset_map.mpr (Cut.box_subset hs))

omit [Fintype I] in
theorem inner_depends (h : ∀ q, N.length q ≤ (3:ℝ)/10 * width L)
    (p : Row N r ω j (innerRows N ω c L v j A) × Fin 2) :
    DependsOn (white N ν r ω b j (innerRows N ω c L v j A) x p)
      (centralBox c L v : Set Site) := by
  have hh := Block.inner_rows_support h p.1.1.property (in_footprint p.1)
  have hm : site N r ω j (innerRows N ω c L v j A) p.1 ∈ centralBox c L v := by
    rw [Block.centralBox,Block.mem_move_box,Nat.cast_mul,Nat.cast_ofNat]
    exact hh.le
  intro σ τ he
  unfold white
  rw [he _ hm]

omit [Fintype I] in
theorem outer_depends (hp : Block.Panel N r ω b j A c L v)
    (h : ∀ q, N.length q ≤ (3:ℝ)/10 * width L)
    (p : Row N r ω j (outerRows N ω c L v j A) × Fin 2) :
    DependsOn (white N ν r ω b j (outerRows N ω c L v j A) x p)
      (distantBox c L v : Set Site) := by
  have hi := p.1.1.property
  have hf := in_footprint p.1
  have hm : site N r ω j (outerRows N ω c L v j A) p.1 ∈ distantBox c L v := by
    refine Finset.mem_sdiff.mpr ⟨in_seven c L v (hp.enclosed (Block.mem_outerRows.mp hi).1 hf),
      fun hn => ?_⟩
    have hb := ((Block.mem_move_box ..).mp hn).trans (Nat.floor_le (by positivity))
    have hl : 0 < (width L : ℝ) := Nat.cast_pos.mpr (Block.width_pos _)
    linarith only [hb,hl,Block.outer_rows_support h hi hf]
  intro σ τ he
  unfold white
  rw [he _ hm]

omit [Fintype I] in
theorem joined_kept (c : Site) (L : ℕ) (v : Site)
    (hwidth : ∀ q, 4 * (N.k : ℝ)^2 ≤ N.length q)
    (hx : ∀ i ∈ A, 0 < N.varying ω b x (j i)) :
    let F := innerRows N ω c L v j A
    let H := outerRows N ω c L v j A
    Block.kept N (Grid.Window.standard N.k N.hk) ν r ω b j A x =
      White.joined (matrix N r ω j F) (matrix N r ω j H)
        (white N ν r ω b j F x) (white N ν r ω b j H x) := by
  intro F H
  have hi (i) (h : i ∈ F) := (hx i (Block.mem_innerRows.mp h).1).le
  have ho (i) (h : i ∈ H) := (hx i (Block.mem_outerRows.mp h).1).le
  funext i σ
  rw [White.joined,Pi.add_apply,project _ _ _ _ _ _ _ _ (fun k _ => hwidth _) hi,
    project _ _ _ _ _ _ _ _ (fun k _ => hwidth _) ho]
  by_cases ha : i.1 ∈ A <;> by_cases hz : Block.inner N ω c L v (j i.1) <;>
    simp [Block.kept,F,H,Block.mem_innerRows,Block.mem_outerRows,ha,hz]

omit [Fintype I] in
theorem both_signal (B : Finset I) (σ : SpinConfiguration 2) :
    Precision.signal (both N ν r ω b j A B x) σ =
      Sum.elim (Precision.signal (white N ν r ω b j A x) σ)
        (Precision.signal (white N ν r ω b j B x) σ) ∘ Equiv.sumProdDistrib _ _ _ := by
  funext p
  rcases p with ⟨u | v,i⟩ <;> rfl

end Cell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse
end
