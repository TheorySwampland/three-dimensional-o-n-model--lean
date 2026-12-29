module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Reduce
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Splits
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Count
import Mathlib.Tactic.Linarith

/-! One cube of small relative size inside the free cube, and the bound
for cubes of bounded size, where the crossing bonds alone pay. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Sheet

open MeasureTheory Finset StatisticalMechanics
open NonGaussian (betaChi boxSum)
open Critical
open Plane (sample)
open Window
open Window.Ramp (truth neighbor_ball)
open Window.Ramp.Shell (Origin)

variable {ν : Window.Ramp.Budget.Plan.Scale.State} {n : ℕ} {J P T : Finset Site} {c : Site}

/-- A large cube with room of twenty radii. Only the part of the record
next to the cube has to be sparse. -/
theorem single (o : Origin ν) (Q : ℝ) (hQ : 0 ≤ Q) : ∃ (C : ℝ) (r₀ : ℕ), 0 ≤ C ∧
    ∀ {n R : ℕ} {c : Site} {J P T : Finset Site}, 0 < R → r₀ ≤ R →
      move c (box (20*R)) ⊆ box n → J ⊆ box n → Thin (J ∩ move c (box (2*R+1))) Q →
      P ⊆ move c (box R) → T ⊆ box n → Disjoint T (move c (box (2*R))) →
      cmi (sample n) J P T ≤ C := by
  obtain ⟨C,r₀,hC,h⟩ := large o Q hQ
  refine ⟨C,r₀,hC,?_⟩
  intro n R c J P T hR hr hn hj hJ hP hT hd
  let N := move c (box (2*R+1))
  let V := move c (box (2*R))
  have hN : N ⊆ window c R := cube_mono (by omega)
  have hw := window_neighbors hR hn
  have hp : P ⊆ V := hP.trans (cube_mono (by omega))
  have hV : V ⊆ N := cube_mono (by omega)
  refine (reduce (V := V) (N := N) (neighbor_ball c (2*R))
    (hN.trans (window_subset hn)) hj hp hT hd).trans ?_
  rw [local_cmi hw (boxSum ν R) (inter_subset_right.trans hN) (hp.trans (hV.trans hN))
    (sdiff_subset.trans hN)]
  exact h PhaseDiagram.XY.aligned hR hr hn (inter_subset_right.trans hN) hJ hP
    (sdiff_subset.trans hN) sdiff_disjoint

/-- Information of a finite set of spins in terms of its volume. -/
theorem crossing {U W : Finset Site} (hu : neighborhood U ⊆ box n) (hj : J ⊆ U) (hp : P ⊆ U)
    (ht : T ⊆ U) (hW : neighborhood P ⊆ W) (hd : Disjoint P (J ∪ T)) :
    cmi (sample n) J P T ≤ 12 * |betaChi| * W.card := by
  have hν : LayerBridge.Surface.InRegion betaChi U (sample n) :=
    Window.Ramp.Budget.Density.in_region _ hu
  have ha : J ∪ T ⊆ U := union_subset hj ht
  have hs : ∀ x ∈ P, ∀ y ∈ J ∪ T, 3*(1/3:ℝ) ≤ dist x y := by
    intro x hx y hy
    have hne : x ≠ y := fun h => disjoint_left.mp hd hx (h ▸ hy)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    have h₁ : (1:ℝ) ≤ dist (x i) (y i) := by
      rw [Int.dist_eq]
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hi)
    linarith [h₁.trans (dist_le_pi_dist x y i)]
  have hf : Window.Ramp.Budget.Buffer.far P blank.support (1/3) = ∅ :=
    filter_empty _
  have hg : Window.Ramp.Budget.Buffer.near P blank.support (1/3) = ∅ :=
    filter_empty _
  obtain ⟨s⟩ := Window.Ramp.Budget.Density.energy (V := J ∪ T) (W := P) (J := W)
    (fun D h => hν D (h.trans (union_subset ha hp))) hd.symm (hW.trans subset_union_right)
  have hm := Window.Ramp.Budget.Buffer.charge (J := J) (P := T) (W := P) hν 1 blank
    (by norm_num : (0:ℝ) < 1/3) hs ha hp (empty_subset _)
    (C := 12 * |betaChi| * W.card) (by
      rw [Window.Ramp.Budget.Buffer.outside,Window.Ramp.Budget.Buffer.inside,hf,hg,
        union_empty,union_empty]
      exact s)
  have he : (Window.Ramp.Budget.Buffer.part blank
      (Window.Ramp.Budget.Buffer.center P blank.support (1/3))).read = ∅ := by
    have h : Window.Ramp.Budget.Buffer.center P blank.support (1/3) = ∅ :=
      subset_empty.mp sdiff_subset
    unfold Window.Ramp.Budget.Buffer.part
    rw [h]
    simp [Window.Ramp.Panel.read]
  rw [blank_read,union_empty,Window.Ramp.Budget.Buffer.price,he] at hm
  rw [local_cmi hu 1 hj hp ht,UniqueCFT.Entropy.cmi_symm]
  simpa [UniqueCFT.Entropy.cmi] using hm

/-- Cubes of bounded radius need no condition on the record. -/
theorem small (s₀ : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {n s : ℕ} {o : Site} {J P T : Finset Site},
    1 ≤ s → s ≤ s₀ → move o (box (8*s)) ⊆ box n → J ⊆ box n → P ⊆ move o (box s) →
      T ⊆ box n → Disjoint T (move o (box (2*s))) → Disjoint P J → cmi (sample n) J P T ≤ C := by
  refine ⟨12 * |betaChi| * (move 0 (box (s₀+1))).card,by positivity,?_⟩
  intro n s o J P T hs hs' hn hj hP hT hd hJ
  let N := move o (box (s+1))
  let V := move o (box s)
  have hN : neighborhood N ⊆ box n :=
    (neighbor_ball o (s+1)).trans ((cube_mono (by omega)).trans hn)
  have hV : V ⊆ N := cube_mono (by omega)
  refine (reduce (V := V) (N := N) (neighbor_ball o s) ((subset_neighborhood N).trans hN) hj hP hT
    (hd.mono_right (cube_mono (by omega)))).trans ?_
  refine (crossing (W := N) hN inter_subset_right (hP.trans hV) sdiff_subset
    ((Stress.Fixed.Construction.Displacement.Report.Layer.Ramp.neighbors hP).trans
      (neighbor_ball o s)) ?_).trans ?_
  · exact disjoint_union_right.mpr ⟨hJ.mono_right inter_subset_left,
      disjoint_left.mpr fun x hx hy => (mem_sdiff.mp hy).2 (hP hx)⟩
  refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) (by positivity)
  unfold N move
  rw [card_map,card_map]
  exact card_le_card ((monotone_nat_of_le_succ PhaseDiagram.Pressure.box_succ) (by omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Sheet
end
