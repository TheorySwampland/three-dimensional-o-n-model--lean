module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Chip
import UniqueCFT.Entropy.Isolated.Open

/-! A pivot turns a moving observation into an increment between
two fixed times. Only the part of the backward moving sector very
near the pivot is charged to the opposite side of the boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Set Loop.Time
open Strong.Opening (exterior exterior_open frameCharge open_matrix)
open Refined.Cell (Seam)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.Isolated (planeNet_openLimit)
open UniqueCFT.Entropy.PulseWord.Algebra

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {τ : ℕ → ℝ} {V : Filter Light.Index} {x : H}
    {D X A F J R Y U W P L B N E : Set ℂ}

local notation "𝓜" => planeNet G.net

def reserve (W B P A : Set ℂ) := exterior W ∪ ((B \ closure P) ∩ exterior A)

theorem reserve_open (hb : IsOpen B) : IsOpen (reserve W B P A) :=
  (exterior_open _).union ((hb.sdiff isClosed_closure).inter (exterior_open _))

theorem reserve_apart : Disjoint (W ∩ P) (reserve W B P A) := by
  refine Set.disjoint_left.mpr ?_
  rintro z hz (h|h)
  · exact h (subset_closure hz.1)
  exact h.1.2 (subset_closure hz.2)

def keep (R P A : Set ℂ) := R ∩ (P ∪ exterior A)

theorem keep_open (hr : IsOpen R) (hp : IsOpen P) : IsOpen (keep R P A) :=
  hr.inter (hp.union (exterior_open _))

theorem cover_keep (m : Seamless 𝓜) (hr : IsOpen R) (hw : IsOpen W) (hp : IsOpen P)
    (hs : Seam 𝓜 (frontier W)) (ht : Seam 𝓜 (frontier P)) (hi : R ∩ W ⊆ B ∪ P) :
    𝓜 (keep R P A) ≤ join (𝓜 (R ∩ W ∩ P)) (𝓜 (reserve W B P A)) := by
  have he := Strong.Hinge.divide_out m (keep_open (A := A) hr hp) hw hs
  have hj := Strong.Hinge.divide m ((keep_open (A := A) hr hp).inter hw) hp ht
  refine he.trans (join_le.mpr ⟨hj.trans (join_mono (m.planar.isotone ?_)
    (m.planar.isotone ?_)),(m.planar.isotone subset_union_left).trans (le_join_right _ _)⟩)
  · exact fun _ h => ⟨⟨h.1.1.1,h.1.2⟩,h.2⟩
  rintro z ⟨⟨⟨h,h'⟩,hz⟩,he'⟩
  have hn : z ∉ P := fun h => he' (subset_closure h)
  exact .inr ⟨⟨(hi ⟨h,hz⟩).resolve_right hn,he'⟩,h'.resolve_left hn⟩

theorem increment [TopologicalSpace.SeparableSpace H] (q : Lower.Source G τ V)
    (v : Vacuum x) (g : Vacuum G.vacuum) (ht : (spatialGain G.vacuum).test (𝓜 (D ∩ A)))
    (c : Chip 𝓜 D X F J A) (hr : IsOpen R) (hw : IsOpen W) (hp : IsOpen P)
    (hb : IsOpen B) (hs : Seam 𝓜 (frontier W)) (hc : Seam 𝓜 (frontier P))
    (hy : Disjoint R Y) (hf : Disjoint Y F) (he : R ∩ F = D ∩ F)
    (hl : L ⊆ R) (hl' : R ∩ W ⊆ L) (hn : N ⊆ R ∩ W ∩ P)
    (hi : R ∩ W ⊆ B ∪ P) (he' : R ∩ W ∩ P ⊆ E) (hm : E ⊆ W ∩ P) (hu : Y ⊆ E) :
    chargeAt x (𝓜 L) (𝓜 R) (𝓜 Y) ≤
      chargeAt x (𝓜 N) (𝓜 E) (𝓜 (reserve W B P A)) + frameCharge x 𝓜 X J (D ∩ A) := by
  have m : Seamless 𝓜 := ⟨q.planar,q.circles⟩
  have hk : keep L P A ⊆ keep R P A := inter_subset_inter_left _ hl
  have hz := q.planar.locality hy
  refine (chargeAt_le_of_interval v.unit (q.planar.isotone (show keep L P A ⊆ L from inter_subset_left)) le_rfl
    (hz.mono (q.planar.isotone hl) le_rfl) hz).trans ?_
  refine (chargeAt_subadditive v.unit hz (q.planar.isotone hk)
    (q.planar.isotone inter_subset_left)).trans (add_le_add ?_ ?_)
  · refine Tip.Covers.bound ?_ v (hz.mono (q.planar.isotone
      (inter_subset_left.trans hl)) le_rfl)
    refine ⟨open_matrix q.planar (planeNet_openLimit _) (reserve_open hb),
      q.planar.locality (reserve_apart.mono_left hm),𝓜 (R ∩ W ∩ P),
      q.planar.isotone hn,q.planar.isotone (fun _ h => ⟨hl' h.1,.inl h.2⟩),
      cover_keep m hr hw hp hs hc hi,?_⟩
    exact join_le.mpr ⟨q.planar.isotone he',q.planar.isotone hu⟩
  exact c.restore q v g ht hr hy hf he (fun _ h => ⟨h.1,.inr h.2⟩) inter_subset_left

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end
