module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Cost.Reading

/-! Use each directional toll in the physical window with the same cut and chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Cost

open Set Metric Real Biarc
open Latitude (belt widths)
open Refined.Cell (envelope Seam)
open Loop (patch)
open Loop.Ratio (radius)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open Ledger (Bank balance amount)
open scoped Pointwise

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x Ω : H} {ξ : ℝ → H}
    {n : ℕ} {A h L l a b s C R θ κ u v t T D B γ q q' : ℝ} {p z y : ℂ} {f k : Frame}
    {F E U V W : Set ℂ} {e : Bool} {j : ℝ × ℝ}

local notation "𝓜" => planeNet G.net

variable [TopologicalSpace.SeparableSpace H]

theorem site (d : Size C h L A) (hj : j ∈ patch)
    (m : Tail.Ready G x (orbit j) (radius j)) (hs : Wing.Setting G ξ T D)
    (ht : Tariff G ξ T D) (hr : t ∈ Icc (10^16*L) Pivot.Tent.arm)
    (hf : Rim n C h F) (he : Rim n C h E) (hi : F ⊆ E) (hv : E ⊆ Physical.hull (radius j))
    (hp : orbit j • E \ orbit j • F ⊆ closedBall p (2*L))
    (hn : (orbit j • E \ orbit j • F).Nonempty)
    (hz : orbit j • E \ orbit j • F ⊆ closedBall z (C*h))
    (ha : |a| ∈ Icc (1/2:ℝ) 10) (hb : |b| ∈ Icc (1/2:ℝ) 10) (hl : 2*L ≤ l)
    (hx : Shoulder C h l a b z (face e (orbit j • F) (orbit j • E))
      (face e (orbit j • E) (orbit j • F)) f k)
    (hu : 0 ≤ u) (hd : Toll (ξ T) 𝓜 a b L t u u)
    (hw : ball p (1000*L) ⊆ chart j) :
    Remote.Fees 𝓜 (ξ T) (chart j) (ball p (1000*L)) (orbit j • F) (orbit j • E)
      (price A L D u u) := by
  have h₀ := orbit_pos hj
  have h₁ := m.state.net
  obtain ⟨h₂,h₃⟩ := Area.disks hx d.small d.within hp hz hn
  exact Remote.site hs ht hx (mul_nonneg (zero_le_one.trans d.one) d.positive.le)
    d.supported d.height ha hb d.small d.scale hl hr hu hd isOpen_ball
    (hf.opened.smul₀ h₀.ne') (he.opened.smul₀ h₀.ne')
    (Cell.disk h₁ p (mul_pos (by norm_num) d.small.1))
    (seam h₁ h₀ d.positive hf) (seam h₁ h₀ d.positive he) (image_mono hi)
    (image_mono (hv.trans (subset_closure.trans (Cell.hull_inside m.ratio)))) h₃ hw h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Cost
end
