module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Restore
import UniqueCFT.Entropy.Isolated.Open

/-! Compare one angular step to a fixed observer. The part
outside the moving corridor is moved to the observer, leaving
one chip at each pole to restore. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit

open Set Metric Loop.Time
open Strong.Hinge (Paid)
open Strong.Opening (open_matrix)
open Pivot (keep keep_open Pin swing swing_open reserve reserve_open reserve_apart cover_keep)
open Refined.Cell (Seam)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.Isolated (planeNet_openLimit)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {T : ℝ} {τ : ℕ → ℝ} {V : Filter Light.Index}
    {R N L Y W E : Set ℂ} {t g s b : ℝ}

local notation "𝓜" => planeNet G.net

theorem increment [TopologicalSpace.SeparableSpace H] (p : Pin 0 t s g)
    (q : Lower.Source G τ V) (v : Vacuum (ξ T)) (hr : Corner.Rotations G ξ)
    (hg : Disk.Great G ξ) (hc : ∀ M, IsOpen M → Set.Nonempty M → Cyclic (𝓜 M) G.vacuum)
    (ho : IsOpen R) (hy : IsOpen Y) (hd : Disjoint R Y)
    (he : R ∩ ball 0 (2*s) = swing bottom t ∩ ball 0 (2*s))
    (hi : (J '' R) ∩ ball 0 (2*s) = swing bottom t ∩ ball 0 (2*s))
    (hf : Disjoint Y (ball 0 (2*s))) (hf' : Disjoint (J '' Y) (ball 0 (2*s)))
    (hp : Paid (ξ T) 𝓜 (s/2) (4*g) 0 b)
    (hw : IsOpen W) (hs : Seam 𝓜 (frontier W))
    (hl : L ⊆ R) (hl' : R ∩ W ⊆ L) (hn : N ⊆ R ∩ W ∩ roof)
    (hb : R ∩ W ⊆ bottom ∪ roof) (he' : R ∩ W ∩ roof ⊆ E)
    (hm : E ⊆ W ∩ roof) (hu : Y ⊆ E) :
    chargeAt (ξ T) (𝓜 L) (𝓜 R) (𝓜 Y) ≤
      chargeAt (ξ T) (𝓜 N) (𝓜 E) (𝓜 (reserve W bottom roof (tips s g))) +
        (ENNReal.ofReal b + ENNReal.ofReal b) := by
  have m : Seamless 𝓜 := ⟨q.planar,q.circles⟩
  have hk : keep L roof (tips s g) ⊆ keep R roof (tips s g) := inter_subset_inter_left _ hl
  have hz := q.planar.locality hd
  have hfroof : Seam 𝓜 (frontier roof) := by
    rw [roof_arc]
    exact (Pivot.axis turn).score_rim m hr 0 0
  refine (chargeAt_le_of_interval v.unit (q.planar.isotone
    (show keep L roof (tips s g) ⊆ L from inter_subset_left)) le_rfl
    (hz.mono (q.planar.isotone hl) le_rfl) hz).trans ?_
  refine (chargeAt_subadditive v.unit hz (q.planar.isotone hk)
    (q.planar.isotone inter_subset_left)).trans (add_le_add ?_
      (restore p q v hr hg hc ho hy hd he hi hf hf' hp))
  refine Tip.Covers.bound ?_ v (hz.mono (q.planar.isotone (inter_subset_left.trans hl)) le_rfl)
  refine ⟨open_matrix q.planar (planeNet_openLimit _) (reserve_open bottom_open),
    q.planar.locality (reserve_apart.mono_left hm),𝓜 (R ∩ W ∩ roof),
    q.planar.isotone hn,q.planar.isotone (fun _ h => ⟨hl' h.1,.inl h.2⟩),
    cover_keep m ho hw roof_open hs hfroof hb,?_⟩
  exact join_le.mpr ⟨q.planar.isotone he',q.planar.isotone hu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit
end
