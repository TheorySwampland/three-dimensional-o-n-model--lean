module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Mesh.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Belt.Region

/-! Relative exterior identities can be restricted across an
intermediate circular seam. An exact inner annulus together with
the outer disk identity also supplies the exterior annulus test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Layer

open Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {Ω x : H}
    {P Q R B : VonNeumannAlgebra H} {I E O T V : Set ℂ}
    {c : ℂ} {s r i o : ℝ}

open Cell (InteriorExact ExteriorExact Resolves index algebra tile)
open UniqueCFT.Entropy.PulseWord.Algebra (join_le join_mono)

variable {A : Set ℂ} {ι : Type} [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ}

theorem outer_of_inner (m : Seamless M) (ho : ExteriorExact M V O)
    (hi : InteriorExact M O E) (he : IsOpen E) (hs : E ⊆ O) (hv : O ⊆ V) :
    ExteriorExact M V (O \ closure E) := by
  refine le_antisymm ?_ (join_le.mpr
    ⟨anti (m.planar.isotone (sdiff_subset.trans hv)),
      m.planar.locality (disjoint_left.mpr fun _ hz hy => hz.2 (subset_closure hy))⟩)
  rw [InteriorExact,truncateRail_eq] at hi
  conv_lhs => rw [← hi,VonNeumannAlgebra.commutant_commutant,ho]
  have hc : closure (O \ closure E) ⊆ Eᶜ :=
    closure_minimal (fun _ hz hy => hz.2 (subset_closure hy)) he.isClosed_compl
  have hd : E ⊆ V \ closure (O \ closure E) := fun _ hz => ⟨hv (hs hz),fun hy => hc hy hz⟩
  exact join_le.mpr ⟨join_mono le_rfl (m.planar.isotone
    (fun _ hz => ⟨hz.1,fun hy => hz.2 (closure_mono sdiff_subset hy)⟩)),
    (m.planar.isotone hd).trans (le_join_right ..)⟩

theorem inner_empty (m : Seamless M) (V : Set ℂ) : InteriorExact M V ∅ := by
  rw [InteriorExact,closure_empty,sdiff_empty]
  exact (truncateRail_le ..).antisymm (le_meet.mpr
    ⟨le_rfl,m.planar.locality (by simp)⟩)

theorem cut (m : Seamless (planeNet G.net)) (hV : IsOpen V)
    (hs : Cell.Seam (planeNet G.net) (frontier V)) (hA : IsOpen A)
    (ha : V ⊆ A) (hi : E ⊆ V) (h : ExteriorExact (planeNet G.net) A E) :
    ExteriorExact (planeNet G.net) V E := by
  refine le_antisymm ?_ (join_le.mpr ⟨anti (m.planar.isotone hi),
    m.planar.locality (disjoint_left.mpr fun _ hz hy => hz.2 (subset_closure hy))⟩)
  rw [h,hs.unbounded m (hA.sdiff isClosed_closure)]
  refine join_le.mpr ⟨(anti (m.planar.isotone ha)).trans (le_join_left ..),?_⟩
  refine (m.planar.isotone ?_).trans
    ((Table.two_open (U := (closure V)ᶜ) m isClosed_closure.isOpen_compl
      (hV.sdiff isClosed_closure)).trans
        (join_mono (m.planar.locality (disjoint_left.mpr fun _ hx hy =>
          hx (subset_closure hy))) le_rfl))
  intro z hz
  by_cases hv : z ∈ closure V
  · exact .inr ⟨interior_subset (by_contra fun hn => hz.2 ⟨hv,hn⟩),hz.1.2⟩
  exact .inl hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Layer
end
