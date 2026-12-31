module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Frame.Pivot.Seam
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Frame.Pivot.Field

/-! Removing the common observation leaves the same conditioning algebra on either description of each side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Collar

open Set Metric Biarc Pivot
open Pivot.Join (patch Data)
open scoped RealInnerProductSpace

variable {f k : Frame} {a b h L r : ℝ} {y : Space} {z : ℂ} {e : Bool} {p : Patch} {s : Support}


open Refined.Cell (Seam rim_inter rim_union)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {T C t u v : ℝ} {F N U : Set ℂ}

local notation "𝓜" => planeNet G.net

open Strong.Opening (frameCharge union_net)

theorem masked (m : Seamless 𝓜) (he : Seam 𝓜 (edge p f b r)) (hf : IsOpen F)
    (e : Bool) {A : Set Space} (ha : IsOpen A) (hl : side e p ⊆ A)
    (hu : A ⊆ free (!e) p (clip (!e) f b r)) :
    𝓜 (((stereo ⁻¹' A) ∩ F) \ closure (stereo ⁻¹' slit p f b r)) =
      𝓜 ((stereo ⁻¹' core e p (clip e f b r)) ∩ F) := by
  apply le_antisymm
  · rw [he.unbounded m (((ha.preimage stereo_continuous).inter hf).sdiff isClosed_closure)]
    refine m.planar.isotone fun z hz => ⟨?_,hz.1.1.2⟩
    rcases partition hz.2 e with hi|hi|hi
    · exact hi
    · exact False.elim (disjoint_left.mp (apart _ _ _) hi (hu hz.1.1.1))
    exact False.elim (hz.1.2 (subset_closure hi))
  have hd := off_closure ((core_open e p (clip e f b r)).preimage stereo_continuous)
    ((away e p f b r).preimage stereo)
  exact m.planar.isotone fun _ hz => ⟨⟨hl hz.1.1,hz.2⟩,disjoint_left.mp hd hz.1⟩

theorem initial (m : Seamless 𝓜) (he : Seam 𝓜 (edge p f b r))
    (v : Vacuum (ξ T)) (hf : IsOpen F) (hu : IsOpen U)
    (hy : Approximable (𝓜 (stereo ⁻¹' slit p f b r))) (hi : stereo ⁻¹' slit p f b r ⊆ F)
    (h₁ : (stereo ⁻¹' core e p (clip e f b r)) ∩ F ⊆ N) (hn : N ⊆ U) (h₂ : U ⊆ F)
    (h₃ : Disjoint U (stereo ⁻¹' core (!e) p (clip (!e) f b r))) :
    chargeAt (ξ T) (𝓜 N) (𝓜 U) (𝓜 F).commutant ≤
      frameCharge (ξ T) 𝓜 (stereo ⁻¹' core e p (clip e f b r)) F (stereo ⁻¹' slit p f b r) := by
  let D := stereo ⁻¹' core e p (clip e f b r)
  let Y := stereo ⁻¹' slit p f b r
  have hd : IsOpen D := (core_open _ _ _).preimage stereo_continuous
  have hz : IsOpen Y := (slit_open _ _ _ _).preimage stereo_continuous
  have ha := m.planar.locality (((away e p f b r).preimage stereo).mono_left
    (show D ∩ F ⊆ D from inter_subset_left))
  have hb : Apart (𝓜 F).commutant (𝓜 Y) := anti (m.planar.isotone hi)
  have hc : Apart (𝓜 U) (𝓜 F).commutant := by
    rw [Apart,VonNeumannAlgebra.commutant_commutant]
    exact m.planar.isotone h₂
  have hh : Tip.Covers (𝓜 N) (𝓜 U) (𝓜 F).commutant (𝓜 (D ∩ F))
      (join (𝓜 (D ∩ F)) (𝓜 F).commutant) (𝓜 Y) := by
    refine ⟨hy,ha.join_left hb,𝓜 (D ∩ F),le_rfl,m.planar.isotone h₁,?_,le_rfl⟩
    rw [← union_net m (hd.inter hf) hz,he.unbounded m hu]
    refine m.planar.isotone fun z h => ?_
    rcases partition h.2 e with hk|hk|hk
    · exact .inl ⟨hk,h₂ h.1⟩
    · exact False.elim (disjoint_left.mp h₃ h.1 hk)
    exact .inr hk
  exact hh.bound v (hc.mono (m.planar.isotone hn) le_rfl)

theorem base_cut (hh : 0 < h) (hd : ‖y-f.base‖ ≤ h/10^10)
    (hy : ‖y‖ = 1) (hc : y ∈ half e (clip e f b (depth h))) :
    h^2/10^16 < sign e (f.score b y) := by
  apply lt_trans _ ((half_clip hy).mp hc)
  unfold depth
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hd 2,sq_pos_of_pos hh]

theorem bound_core (g : Data f k a b h L) (w : Facing f k a b h L e N U) :
    (stereo ⁻¹' core e (patch f k a b L) (clip e f b (depth h))) ∩ f.disk (2*L) ⊆ N := by
  intro z hz
  rcases le_or_gt ‖stereo z-f.base‖ (h/10^10) with hd|hd
  · exact w.inner z hz.2 hd (base_cut g.pos hd (stereo_unit z) hz.1.2)
  exact w.positive z hz.2 hd ((side_local g (stereo_unit z)
    (le_of_lt hz.2)).mp hz.1.1)

theorem disjoint_core (g : Data f k a b h L) (w : Facing f k a b h L e N U) :
    Disjoint U (stereo ⁻¹' core (!e) (patch f k a b L) (clip (!e) f b (depth h))) := by
  refine disjoint_left.mpr fun z hz hu => ?_
  rcases le_or_gt ‖stereo z-f.base‖ (h/10^10) with hd|hd
  · have hi := base_cut g.pos hd (stereo_unit z) hu.2
    rw [sign_not] at hi
    exact w.outer z (w.inside hz) hd (by linarith only [hi]) hz
  have hi := (side_local g (stereo_unit z) (le_of_lt (w.inside hz))).mp hu.1
  rw [sign_not,neg_pos] at hi
  exact w.negative z (w.inside hz) hd hi hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Collar
end
