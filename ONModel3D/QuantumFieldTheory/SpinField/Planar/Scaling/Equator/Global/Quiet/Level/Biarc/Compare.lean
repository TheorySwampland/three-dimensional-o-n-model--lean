module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Seam
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Tip.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Invert.Sphere
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Opening.Frame
import UniqueCFT.Conformal.WordVacuum

/-! Move all conditioning outside the smaller frame to the remote
observer. Any change inside that frame which covers the given
increment is then an upper bound for the original reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc

open Set Metric
open Refined.Cell (Seam)
open Strong.Opening (union_net separate_frame)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x : H} {L U K F D E : Set ℂ}

local notation "M" => planeNet G.net

theorem exterior_matrix [TopologicalSpace.SeparableSpace H] (hM : Seamless M) (hC : Corner.Circles G) (hΩ : ‖G.vacuum‖ = 1)
    (ho : IsOpen K) (hb : Bornology.IsBounded K) (hn : K.Nonempty) :
    Approximable (M K).commutant := by
  have hc (A : Set ℂ) (ha : IsOpen A) (hs : A.Nonempty) : Cyclic (M A) G.vacuum := by
    obtain ⟨z,hz⟩ := hs
    obtain ⟨r,hr,hi⟩ := isOpen_iff.mp ha z hz
    obtain ⟨ht,-⟩ := hC z r hr
    have ht' : Cyclic (M (ball z r)) G.vacuum := ht.1
    exact ht'.mono (hM.planar.isotone hi)
  have hn' : (closure K)ᶜ.Nonempty :=
    Set.ne_empty_iff_nonempty.mp (by simpa using hb.isCompact_closure.ne_univ)
  exact Modular.commutant (UniqueCFT.Entropy.PulseWord.Algebra.vacuum hΩ).modular (hc _ ho hn)
    ((hc _ isClosed_closure.isOpen_compl hn').mono
      (hM.planar.locality (disjoint_compl_left.mono_right subset_closure)))
    (hM.planar.matrix _ ho hb)

theorem gain_join (hM : Seamless M) (hl : IsOpen L) (hu : IsOpen U) (h : L ⊆ U)
    (hs : Seam M (frontier L)) : M U = join (M L) (M (U \ closure L)) := by
  refine le_antisymm ?_ (join_le.mpr ⟨hM.planar.isotone h,hM.planar.isotone sdiff_subset⟩)
  conv_lhs => rw [hs.unbounded hM hu]
  rw [← union_net hM hl (hu.sdiff isClosed_closure)]
  apply hM.planar.isotone
  intro z hz
  by_cases hc : z ∈ closure L
  · exact .inl (interior_subset (by_contra fun hi => hz.2 ⟨hc,hi⟩))
  exact .inr ⟨hz.1,hc⟩

theorem enclosed (v : Vacuum x) (hM : Seamless M) (hl : IsOpen L)
    (hu : IsOpen U) (hb : Bornology.IsBounded U) (hk : IsOpen K)
    (hs : Seam M (frontier L)) (hs' : Seam M (frontier K))
    (hy : Approximable (M K).commutant) (hlu : L ⊆ U) (huf : U ⊆ F)
    (hkf : K ⊆ F) (hd : D ⊆ L ∩ K) (he : U ∩ K ⊆ E) (hek : E ⊆ K)
    (ha : U \ closure L ⊆ K) :
    chargeAt x (M L) (M U) (M F).commutant ≤ chargeAt x (M D) (M E) (M K).commutant := by
  have hm : Apart (M U) (M F).commutant := by
    rw [Apart,VonNeumannAlgebra.commutant_commutant]
    exact hM.planar.isotone huf
  have hp := hM.planar.locality (show Disjoint L (U \ closure L) from
    Set.disjoint_left.mpr fun _ hz hx => hx.2 (subset_closure hz))
  rw [gain_join hM hl hu hlu hs]
  refine Tip.single_sweep v (hM.planar.matrix _ (hu.sdiff isClosed_closure)
    (hb.subset sdiff_subset)) hp (hm.mono (hM.planar.isotone hlu) le_rfl)
    (hm.mono (hM.planar.isotone sdiff_subset) le_rfl) ?_
  refine ⟨hy,?_,M (L ∩ K),hM.planar.isotone hd,hM.planar.isotone inter_subset_left,
    join_le.mpr ⟨separate_frame hM hl hk hs',
      (anti (hM.planar.isotone hkf)).trans (le_join_right ..)⟩,?_⟩
  · rw [Apart,VonNeumannAlgebra.commutant_commutant]
    exact hM.planar.isotone hek
  exact join_le.mpr ⟨hM.planar.isotone ((inter_subset_inter_left _ hlu).trans he),
    hM.planar.isotone ((subset_inter sdiff_subset ha).trans he)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc
end
