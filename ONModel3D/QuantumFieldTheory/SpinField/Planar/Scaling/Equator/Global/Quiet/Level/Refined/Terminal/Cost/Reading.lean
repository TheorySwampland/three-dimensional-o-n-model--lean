module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Cost.Size
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Area.Window

/-! Obtain the local radial inequality from the canonical reading and two physical price bounds. -/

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

theorem reading (d : Size C h L A) (hj : j ∈ patch)
    (m : Tail.Ready G x (orbit j) (radius j)) (b₀ : Bank G x)
    (hB : 0 < B) (hg : 0 < γ)
    (g : ∀ R ∈ Ioc (0:ℝ) (2000*L), Tail.Local G x n C B γ R)
    (hf : Rim n C h F) (he : Rim n C h E) (hi : F ⊆ E) (hv : E ⊆ Physical.hull (radius j))
    (hx : Vacuum x) (ho : Vacuum G.vacuum) (hq : 0 ≤ q) (hq' : 0 ≤ q')
    (hw : ball p (1000*L) ⊆ ball 0 10)
    (hp : orbit j • E \ orbit j • F ⊆ closedBall p (2*L))
    (hn : (orbit j • E \ orbit j • F).Nonempty)
    (fees : ball p (1000*L) ⊆ chart j →
      Remote.Fees 𝓜 x (chart j) (ball p (1000*L)) (orbit j • F) (orbit j • E) q ∧
      Remote.Fees 𝓜 G.vacuum (chart j) (ball p (1000*L)) (orbit j • F) (orbit j • E) q') :
    |value G x j E - value G x j F| ≤
      B*(2000*L)^γ*(2000*L) + 3*(q+q') +
        (balance G x (ball p (1000*L)) (orbit j • E) -
          balance G x (ball p (1000*L)) (orbit j • F)) := by
  have hs := orbit_pos hj
  obtain ⟨R,y,w,hR,hy,hh⟩ := Area.window d.small d.within d.one d.positive
    d.thin d.stable (Strong.orbit_bounds hj) m.ratio hv hp hn
  have hu := hv.trans (subset_closure.trans (Cell.hull_inside m.ratio))
  obtain ⟨hf₁,hf₂⟩ := fees (by rw [← hy]; exact image_mono w.inside.inside)
  have h₀ := m.state.net
  have h₁ := m.ordinary.chart.mono (h₀.placed hs) m.unit m.vacuum hv
  have h₂ : Approximable (𝓜 (chart j)).commutant := by
    have h₃ : (envelope (radius j)).Nonempty := ⟨0,mem_ball_self (Cell.chart_pos m.ratio)⟩
    exact exterior_matrix h₀ m.state.circles m.vacuum
      ((show IsOpen (envelope (radius j)) from isOpen_ball).smul₀ hs.ne')
      ((show Bornology.IsBounded (envelope (radius j)) from isBounded_ball).smul₀ _)
      (h₃.image _)
  have h₄ : orbit j • F ⊆ orbit j • E := image_mono hi
  have h₅ : orbit j • E ⊆ chart j := image_mono hu
  apply Ledger.bound b₀ hw h₄
    (Ledger.limits hx hf₁ hq (h₀.planar.isotone h₄) (h₀.planar.isotone h₅) h₂ h₁.1)
    (Ledger.limits ho hf₂ hq' (h₀.planar.isotone h₄) (h₀.planar.isotone h₅) h₂ h₁.2)
  have hr := g R ⟨w.size.1,hR⟩ j hj m h y w F E hf he hi hu hh
  rw [Tail.residual,Table.net,Ledger.scale hs,hy] at hr
  exact hr.trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow w.size.1.le hR hg.le) hB.le) hR w.size.1.le
    (mul_nonneg hB.le (Real.rpow_nonneg (w.size.1.le.trans hR) _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Cost
end
