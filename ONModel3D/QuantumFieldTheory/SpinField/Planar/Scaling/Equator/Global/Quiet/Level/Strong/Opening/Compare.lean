module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Opening.Strip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Opening.Width
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Opening.End
import Mathlib.Tactic.Linarith

/-! Charge comparisons do not require an exact matrix realization of
the common base. Enlarge the first partner to the entire cut and use
the record only for the endpoint partner. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong

open Set
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Sweep (PlanarLocal)
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {x : H} {A B P X W C : VonNeumannAlgebra H} {ε : ℝ}

theorem Ordinary.mono {A' B' : VonNeumannAlgebra H} (h : Ordinary x A B ε)
    (hx : ‖x‖ = 1) (hab : Apart A B) (ha : A' ≤ A) (hb : B' ≤ B) : Ordinary x A' B' ε :=
  fun F hf hF => (hf.mutual_mono hx hb (hab.mono (hF.trans ha) le_rfl)).trans
    (h F hf (hF.trans ha))

theorem Comparison.smaller (h : Comparison x A B C ε) (hp : P ≤ A) : Comparison x P B C ε :=
  fun F hf hF => h F hf (hF.trans hp)

namespace Opening

variable {K b w h : ℝ} {d f : ℂ → ℝ} {D E F : Set ℂ} {M : Set ℂ → VonNeumannAlgebra H}

theorem cut_apart (s : Strip D d f K b w h) :
    Disjoint (exterior (rest d f w)) D := by
  refine Set.disjoint_left.mpr fun z hz hd => hz (subset_closure ?_)
  exact ⟨s.inside _ hd,(show w < h by linarith only [s.pos,s.gap]).trans (s.away z hd)⟩

theorem Strip.comparison (s : Strip D d f K b w h) (he : Estimates x M K b ε)
    (hm : PlanarLocal M) (ho : IsOpen D)
    (hr : DualAt M (rest d f w)) (hs : DualAt M (unread d f b w h)) :
    Comparison x (M D) (M (exterior (rest d f w))) (M (exterior (unread d f b w h))) (ε+ε) := by
  have hd := s.depth.continuous
  have hf := s.width.continuous
  obtain ⟨X,Z,W₀,W₁,ha,hi,hc,hz⟩ := s.aperture
  exact he.comparison ho (exterior_open _) (exterior_open _)
    (hr.exterior hm (rest_open hd hf _)) (hs.exterior hm (unread_open hd hf _ _ _))
    ha hi hc hz.symm.subset (hz.subset.trans subset_closure)

theorem Strip.charge (s : Strip D d f K b w h) (he : Estimates x M K b ε)
    (v : Vacuum x) (hm : PlanarLocal M) (ho : IsOpen D)
    (hr : DualAt M (rest d f w)) (hs : DualAt M (unread d f b w h))
    (hp : P ≤ M D) (hx : X ≤ M (exterior (rest d f w)))
    (hw : W ≤ M (exterior (rest d f w))) :
    chargeAt x X (join X W) P ≤
      chargeAt x X (M (exterior (unread d f b w h))) P + ENNReal.ofReal (ε+ε) := by
  have hq := (hm.locality (cut_apart s)).mono le_rfl hp
  exact compare v hq (hq.mono hx le_rfl) (join_le.mpr ⟨hx,hw⟩)
    ((s.comparison he hm ho hr hs).smaller hp)

theorem separated (hf : LipschitzWith 1 f) (hb : b ≤ w)
    (hk : ∀ z ∈ D, ‖z‖ ≤ K) (hd : ∀ z ∈ D, f z ≤ -w) (hg : ∀ z ∈ E, w ≤ f z) :
    Gap K b D E := by
  refine ⟨hk,fun z hz u hu => ?_⟩
  rw [dist_comm]
  linarith only [hb,hd z hz,hg u hu,lip_sub hf u z]

theorem separated_ordinary (h : Estimates x M K b ε)
    (hm : PlanarLocal M) (hx : ‖x‖ = 1) (hb : 0 < b)
    (hd : IsOpen D) (he : IsOpen E) (hg : Gap K b D E) (ha : A ≤ M D) (hc : B ≤ M E) :
    Ordinary x A B ε :=
  (h.ordinary hd he hg).mono hx (hm.locality (hg.disjoint hb)) ha hc

theorem cap_le {U : VonNeumannAlgebra H} (hD : DualAt M D) (hu : M D ≤ U)
    (hc : M (exterior D) ≤ join (join X P) W) : cap (join X P) W ≤ U := by
  unfold DualAt at hD
  exact (anti hc).trans (hD.le.trans hu)

end Opening
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong
