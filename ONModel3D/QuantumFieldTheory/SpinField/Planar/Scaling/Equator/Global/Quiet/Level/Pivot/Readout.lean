module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Localize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Slice
import Mathlib.Tactic.Linarith

/-! A local price for a chamber increment. The bound depends only
on its scale and two curvatures. The position of the readout and
the frame may be chosen separately at every step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Real Set Metric Biarc Loop.Time
open Strong.Hinge (Paid)
open Refined.Cell (Seam)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

namespace Tent

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {T C u v w t α β x L : ℝ} {τ : ℕ → ℝ} {V : Filter Light.Index}
    {f : Frame} {N U K : Set ℂ}

structure Budget (x : H) (M : Set ℂ → VonNeumannAlgebra H) (α β L t u v w : ℝ) : Prop where
  scale : t ∈ Icc (10^16*L) arm
  first : Paid x M (chip L/2) (4*tip L) (-α) u
  last : Paid x M (chip L/2) (4*tip L) (-β) v
  first' : Paid x M (chip L/2) (4*tip L) α u
  last' : Paid x M (chip L/2) (4*tip L) β v
  floor : Paid x M t (width L) β w

local notation "𝓜" => planeNet G.net

theorem Data.readout [TopologicalSpace.SeparableSpace H] (h : Data f α β x L)
    (q : Lower.Source G τ V) (vx : Vacuum (ξ T))
    (hr : Corner.Rotations G ξ) (hl : Disk.Rotation.Line G ξ) (hc : Corner.Circles G)
    (hC : 0 ≤ C) (hU : Uniform (ξ T) 𝓜 C)
    (hb : Budget (ξ T) 𝓜 α β L t u v w)
    (hs : Slice f α β x L N U) (hn : IsOpen N) (hu : IsOpen U)
    (hm : Bornology.IsBounded U) (he : Seam 𝓜 (frontier N))
    (h₁ : N ⊆ U) (h₂ : U ⊆ K) (h₃ : window f x L ⊆ K)
    (h₄ : U \ closure N ⊆ window f x L) :
    chargeAt (ξ T) (𝓜 N) (𝓜 U) (𝓜 K).commutant ≤ cost L C u v w := by
  have m : Seamless 𝓜 := ⟨q.planar,q.circles⟩
  have hy : stereo ⁻¹' screen f α β x L ⊆ window f x L :=
    fun _ hz => ((view f α β x L).near _ hz).trans_lt (by linarith only [h.length.1])
  have hd : Disjoint (stereo ⁻¹' (patch f α β x L).below) (stereo ⁻¹' screen f α β x L) :=
    disjoint_left.mpr fun _ hz hy => disjoint_left.mp (patch f α β x L).disjoint hz hy.1
  obtain ⟨hs₁,hs₂⟩ := h.seams m hr
  refine localize m vx hc q.unit hn hu hm
    ((patch f α β x L).below_open.preimage stereo_continuous) (window_open _ _ _)
    ((screen_open f α β x L).preimage stereo_continuous)
    (isBounded_ball.subset h.enclosed) he (window_rim m hr _ _ _) hs₁
    h₁ h₂ h₃ h₄ (h.initial hs) hy hd (h.final hs) ?_
  exact fun hY => h.price q vx hr hl hc hC hU (screen_open f α β x L) hY hs₂
    (view f α β x L) hd hb.scale hb.first hb.last hb.first' hb.last' hb.floor

end Tent

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end
