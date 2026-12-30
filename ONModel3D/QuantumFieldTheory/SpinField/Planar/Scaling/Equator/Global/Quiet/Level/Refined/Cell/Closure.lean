module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cell.Seam
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Table.Annulus
import UniqueCFT.Entropy.Isolated.Open

/-! Relative commutants inside a fixed chart. Exact duality of
the open difference suffices in one direction, and exact duality
of the inner region suffices in the other direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cell

open Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {A B E F : Set ℂ} {z : ℂ} {r : ℝ}
    {ι : Type*}

open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Loop.Time

variable {G : Ground H} {τ : ℕ → ℝ} {V : Filter Light.Index} {κ s : ℝ}

def InteriorExact (M : Set ℂ → VonNeumannAlgebra H) (A E : Set ℂ) : Prop :=
  truncateRail (M A) (M E) = M (A \ closure E)

def ExteriorExact (M : Set ℂ → VonNeumannAlgebra H) (A E : Set ℂ) : Prop :=
  (M E).commutant = join (M A).commutant (M (A \ closure E))

theorem Seam.unbounded (h : Seam (planeNet G.net) E) (w : Seamless (planeNet G.net))
    (ho : IsOpen A) : planeNet G.net A = planeNet G.net (A \ E) := by
  refine le_antisymm ?_ (w.planar.isotone sdiff_subset)
  let D (n : ℕ) := A ∩ ball (0:ℂ) n
  have hm : Monotone D := fun _ _ hl =>
    inter_subset_inter_right _ (ball_subset_ball (Nat.cast_le.mpr hl))
  have he : A = ⋃ n, D n := by
    refine Subset.antisymm ?_ (iUnion_subset fun _ => inter_subset_left)
    intro z hz
    obtain ⟨n,hn⟩ := exists_nat_gt ‖z‖
    exact mem_iUnion.mpr ⟨n,hz,mem_ball_zero_iff.mpr hn⟩
  conv_lhs => rw [he]
  refine UniqueCFT.Entropy.Isolated.planeNet_openLimit G.net D hm
    (fun _ => ho.inter isOpen_ball) _ fun n => ?_
  rw [h.remove (A := D n) (ho.inter isOpen_ball) (isBounded_ball.subset inter_subset_right)]
  exact w.planar.isotone (fun _ hz => ⟨hz.1.1,hz.2⟩)

theorem outer_subset (w : Seamless (planeNet G.net)) (ha : Seam (planeNet G.net) (frontier A))
    (ho : IsOpen E) (hs : Seam (planeNet G.net) (frontier E)) :
    planeNet G.net (closure (A \ closure E))ᶜ ≤
      join (planeNet G.net A).commutant (planeNet G.net E) := by
  rw [(ha.union hs).unbounded w isClosed_closure.isOpen_compl]
  refine (w.planar.isotone ?_).trans
    ((Table.two_open (U := (closure A)ᶜ) w isClosed_closure.isOpen_compl ho).trans
      (join_mono (w.planar.locality (disjoint_left.mpr fun _ h h' =>
        h (subset_closure h'))) le_rfl))
  intro z hz
  by_cases hc : z ∈ closure A
  · have hi : z ∈ A := interior_subset (by_contra fun h => hz.2 (.inl ⟨hc,h⟩))
    have he : z ∈ closure E := by_contra fun h => hz.1 (subset_closure ⟨hi,h⟩)
    exact .inr (interior_subset (by_contra fun h => hz.2 (.inr ⟨he,h⟩)))
  exact .inl hc

theorem interior_exact (w : Seamless (planeNet G.net)) (ha : Seam (planeNet G.net) (frontier A))
    (ho : IsOpen E) (hs : Seam (planeNet G.net) (frontier E))
    (he : (planeNet G.net (closure (A \ closure E))ᶜ).commutant =
      planeNet G.net (A \ closure E)) :
    InteriorExact (planeNet G.net) A E := by
  refine le_antisymm ?_ (le_meet.mpr ⟨w.planar.isotone sdiff_subset,
    w.planar.locality (disjoint_left.mpr fun _ h h' => h.2 (subset_closure h'))⟩)
  rw [truncateRail_eq,← he]
  exact anti (outer_subset w ha ho hs)

theorem exterior_exact (w : Seamless (planeNet G.net)) (ho : IsOpen A)
    (ha : Seam (planeNet G.net) (frontier A)) (hi : E ⊆ A)
    (he : (planeNet G.net (closure E)ᶜ).commutant = planeNet G.net E) :
    ExteriorExact (planeNet G.net) A E := by
  refine le_antisymm ?_ (join_le.mpr ⟨anti (w.planar.isotone hi),
    w.planar.locality (disjoint_left.mpr fun _ h h' => h.2 (subset_closure h'))⟩)
  conv_lhs => rw [← he,VonNeumannAlgebra.commutant_commutant,ha.unbounded w isClosed_closure.isOpen_compl]
  refine (w.planar.isotone ?_).trans
    ((Table.two_open (U := (closure A)ᶜ) w isClosed_closure.isOpen_compl (ho.sdiff isClosed_closure)).trans
      (join_mono (w.planar.locality (disjoint_left.mpr fun _ h h' =>
        h (subset_closure h'))) le_rfl))
  intro z hz
  by_cases hc : z ∈ closure A
  · exact .inr ⟨interior_subset (by_contra fun h => hz.2 ⟨hc,h⟩),hz.1⟩
  exact .inl hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cell
