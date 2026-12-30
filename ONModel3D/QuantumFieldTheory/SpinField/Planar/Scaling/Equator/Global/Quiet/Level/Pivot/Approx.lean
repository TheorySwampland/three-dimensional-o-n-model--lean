module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Opening.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Compare

/-! Inner limits for a changing local condition. The test and the
external frame stay fixed. The same argument lets a swept region
reach its tip through increasing open truncations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Set Filter
open Strong.Opening (frameCharge separate_frame)
open Refined.Cell (Seam)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.Isolated (inner_increasing planeNet_openLimit)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x : H} {u : ℝ≥0∞} {D F Y N U : Set ℂ}
    {A : ℕ → Set ℂ} {P Q Z : VonNeumannAlgebra H} {R S : ℕ → VonNeumannAlgebra H}

local notation "𝓜" => planeNet G.net

theorem charge_inner (hx : ‖x‖ = 1) (hr : ∀ n, R n ≤ P) (hs : Inner x S Q)
    (hp : Apart P Z) (hq : Apart Q Z) (h : ∀ n, chargeAt x (R n) (S n) Z ≤ u) :
    chargeAt x P Q Z ≤ u := by
  refine chargeAt_le fun J hj hJ => ?_
  have ht := ENNReal.tendsto_ofReal ((hs.mutual_tendsto hx hj
    (hq.symm.mono hJ le_rfl)).sub_const (mutualInfo x J P))
  refine le_of_tendsto ht (Eventually.of_forall fun n => ?_)
  exact (ENNReal.ofReal_le_ofReal (sub_le_sub le_rfl
    (hj.mutual_mono hx (hr n) (hp.symm.mono hJ le_rfl)))).trans
      ((change_le hj hJ _ _ _).trans (h n))

theorem frame_inner (m : Seamless 𝓜) (hx : ‖x‖ = 1) (hf : IsOpen F)
    (hd : Disjoint D Y) (hy : Y ⊆ F) (ha : Monotone A) (ho : ∀ n, IsOpen (A n))
    (he : ⋃ n, A n = D) (h : ∀ n, frameCharge x 𝓜 (A n) F Y ≤ u) :
    frameCharge x 𝓜 D F Y ≤ u := by
  have h₁ : Monotone (fun n => A n ∩ F) :=
    fun _ _ h => inter_subset_inter_left _ (ha h)
  have h₂ : ⋃ n, A n ∩ F = D ∩ F := by rw [← iUnion_inter,he]
  have h₃ (n : ℕ) : 𝓜 (A n ∩ F) ≤ 𝓜 (D ∩ F) :=
    m.planar.isotone ((subset_iUnion (fun n => A n ∩ F) n).trans h₂.subset)
  have hz := m.planar.locality (hd.mono_left (show D ∩ F ⊆ D from inter_subset_left))
  have hp : Apart (𝓜 F).commutant (𝓜 Y) := anti (m.planar.isotone hy)
  unfold frameCharge at *
  refine charge_inner (S := fun n => join (𝓜 (A n ∩ F)) (𝓜 F).commutant)
    hx h₃ ?_ hz (hz.join_left hp) h
  refine inner_increasing (fun _ _ h => join_mono (m.planar.isotone (h₁ h)) le_rfl)
    (fun n => join_mono (h₃ n) le_rfl) ?_ x
  intro B hb
  refine join_le.mpr ⟨?_,(join_le.mp (hb 0)).2⟩
  rw [← h₂]
  exact planeNet_openLimit G.net _ h₁ (fun n => (ho n).inter hf) _
    fun n => (join_le.mp (hb n)).1

theorem open_charge (m : Seamless 𝓜) (hx : ‖x‖ = 1) (ha : Monotone A)
    (ho : ∀ n, IsOpen (A n)) (he : ⋃ n, A n = U) (hn : N ⊆ U) (hz : Apart (𝓜 U) Z)
    (h : ∀ n, chargeAt x (𝓜 N) (𝓜 (A n)) Z ≤ u) :
    chargeAt x (𝓜 N) (𝓜 U) Z ≤ u :=
  charge_inner (R := fun _ => 𝓜 N) hx (fun _ => le_rfl)
    ((planeNet_openLimit G.net).inner m.planar.isotone ha ho he x)
      (hz.mono (m.planar.isotone hn) le_rfl) hz h

theorem frame_control (m : Seamless 𝓜) (v : Vacuum x)
    (hn : IsOpen N) (hu : IsOpen U) (hf : IsOpen F) (hi : N ⊆ U)
    (hs : Seam 𝓜 (frontier N)) (hr : Seam 𝓜 (frontier F))
    (hz : Apart (𝓜 U) Z) (he : Apart Z (𝓜 F))
    (hb : Bornology.IsBounded F) (hy : U \ closure N ⊆ F) :
    chargeAt x (𝓜 N) (𝓜 U) Z ≤ frameCharge x 𝓜 N F (U \ closure N) := by
  have hj := m.planar.locality (show Disjoint N (U \ closure N) from
    Set.disjoint_left.mpr fun _ h h' => h'.2 (subset_closure h))
  have hx : Apart (𝓜 F).commutant (𝓜 (U \ closure N)) := anti (m.planar.isotone hy)
  rw [Biarc.gain_join m hn hu hi hs]
  exact (FiniteChain.info_le v.finite v.unit (adjoins x)
    (m.planar.matrix _ (hu.sdiff isClosed_closure) (hb.subset hy)) hj.symm
    (hz.mono (m.planar.isotone sdiff_subset) le_rfl)
    (hz.mono (m.planar.isotone hi) le_rfl)).trans
    (chargeAt_le_of_interval v.unit (m.planar.isotone inter_subset_left)
      (join_le.mpr ⟨separate_frame m hn hf hr,he.trans (le_join_right _ _)⟩) hj
        ((hj.mono (m.planar.isotone inter_subset_left) le_rfl).join_left hx))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end
