module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Tip.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Hinge.Tip

/-! A small piece removed from a given region can be paid for
by reading that piece on the opposite side of the boundary. The
hole has one larger and one smaller frame around it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Set Loop.Time
open Strong.Opening (exterior frameCharge separate_frame union_net)
open Refined.Cell (Seam)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {τ : ℕ → ℝ} {V : Filter Light.Index} {x : H}
    {D X A F J R Y U : Set ℂ} {M : Set ℂ → VonNeumannAlgebra H}

structure Chip (M : Set ℂ → VonNeumannAlgebra H) (D X F J A : Set ℂ) : Prop where
  side : IsOpen D
  other : IsOpen X
  large : IsOpen F
  small : IsOpen J
  hole : IsOpen A
  big : Seam M (frontier F)
  rim : Seam M (frontier J)
  cut : Seam M (frontier A)
  seam : Seam M (frontier D)
  bounded : Bornology.IsBounded J
  apart : Disjoint D X
  cover : A \ closure D ⊆ X
  contained : A ⊆ F
  inside : D ∩ A ⊆ J
  nested : J ⊆ F
  room : ((D ∩ F) \ closure A).Nonempty
  shift : Push (X ∪ A) J ((D ∩ F) \ closure A)

local notation "𝓜" => planeNet G.net

namespace Chip

variable (c : Chip (planeNet G.net) D X F J A)

include c

theorem covers (m : Seamless 𝓜) :
    𝓜 (X ∪ A) ≤ join (𝓜 X) (𝓜 (D ∩ A)) := by
  rw [union_net m c.other c.hole]
  refine join_le.mpr ⟨le_join_left _ _,(Strong.Hinge.divide m c.hole c.side c.seam).trans ?_⟩
  rw [inter_comm,join_comm (𝓜 (D ∩ A))]
  exact join_mono (m.planar.isotone c.cover) le_rfl

theorem reverse (q : Lower.Source G τ V) (v : Vacuum x) (g : Vacuum G.vacuum)
    (ht : (spatialGain G.vacuum).test (𝓜 (D ∩ A))) :
    chargeAt x (𝓜 ((D ∩ F) \ closure A))
      (join (𝓜 ((D ∩ F) \ closure A)) (𝓜 F).commutant) (𝓜 (D ∩ A)) ≤
        frameCharge x 𝓜 X J (D ∩ A) := by
  have m : Seamless 𝓜 := ⟨q.planar,q.circles⟩
  have hx := q.planar.locality (c.apart.symm.mono
    (show X ∩ J ⊆ X from inter_subset_left) (show D ∩ A ⊆ D from inter_subset_left))
  have hy : Apart (𝓜 J).commutant (𝓜 (D ∩ A)) := anti (q.planar.isotone c.inside)
  have hz := q.planar.locality (show Disjoint ((D ∩ F) \ closure A) (D ∩ A) from
    Set.disjoint_left.mpr fun _ h h' => h.2 (subset_closure h'.2))
  have hn : Apart (𝓜 F).commutant (𝓜 (D ∩ A)) := anti (q.planar.isotone (c.inside.trans c.nested))
  unfold frameCharge
  refine le_trans (chargeAt_le_of_interval v.unit ?_ ?_ hz (cap_apart _ _))
    (Strong.Opening.dual_test v g (le_join_left _ _) (hx.join_left hy) ht)
  · refine le_trans (anti ?_) (c.shift.outer q (c.other.union c.hole) c.bounded
      ((c.side.inter c.large).sdiff isClosed_closure) c.room)
    have hh := (c.covers m).trans (join_mono (separate_frame m c.other c.small c.rim) le_rfl)
    exact join_le.mpr ⟨hh,(le_join_right _ _).trans (le_join_left _ _)⟩
  have he := q.planar.locality (c.apart.mono
    (show (D ∩ F) \ closure A ⊆ D from sdiff_subset.trans inter_subset_left)
    (show X ∩ J ⊆ X from inter_subset_left))
  have hu : Apart (𝓜 F).commutant (𝓜 (X ∩ J)) :=
    anti (q.planar.isotone (inter_subset_right.trans c.nested))
  exact (he.join_left hu).join_right (hz.join_left hn)

theorem restore (q : Lower.Source G τ V) (v : Vacuum x) (g : Vacuum G.vacuum)
    (ht : (spatialGain G.vacuum).test (𝓜 (D ∩ A))) (hr : IsOpen R)
    (hey : Disjoint R Y) (hf : Disjoint Y F) (he : R ∩ F = D ∩ F)
    (hu : R \ closure A ⊆ U) (hu' : U ⊆ R) :
    chargeAt x (𝓜 U) (𝓜 R) (𝓜 Y) ≤ frameCharge x 𝓜 X J (D ∩ A) := by
  have m : Seamless 𝓜 := ⟨q.planar,q.circles⟩
  refine le_trans (Tip.Covers.bound ?_ v (q.planar.locality (hey.mono_left hu')))
    (c.reverse q v g ht)
  have hd := q.planar.locality (show Disjoint ((D ∩ F) \ closure A) (D ∩ A) from
    Set.disjoint_left.mpr fun _ h h' => h.2 (subset_closure h'.2))
  have hn : Apart (𝓜 F).commutant (𝓜 (D ∩ A)) := anti (q.planar.isotone (c.inside.trans c.nested))
  refine ⟨spatial_approximable ht,hd.join_left hn,𝓜 (R \ closure A),
    q.planar.isotone ?_,q.planar.isotone hu,?_,?_⟩
  · rw [← he]
    exact fun _ h => ⟨h.1.1,h.2⟩
  · have hi : R ∩ A ⊆ D ∩ A := by
      intro z h
      have h' : z ∈ R ∩ F := ⟨h.1,c.contained h.2⟩
      rw [he] at h'
      exact ⟨h'.1,h.2⟩
    have hk := Strong.Hinge.divide m hr c.hole c.cut
    rw [join_comm] at hk
    exact hk.trans (join_mono le_rfl (q.planar.isotone hi))
  have hh := separate_frame m (X := R \ closure A) (hr.sdiff isClosed_closure) c.large c.big
  have hi : (R \ closure A) ∩ F ⊆ (D ∩ F) \ closure A := by
    rw [← he]
    exact fun _ h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩
  exact join_le.mpr ⟨hh.trans (join_mono (q.planar.isotone hi) le_rfl),
    (q.planar.locality hf).trans (le_join_right _ _)⟩

end Chip
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end
