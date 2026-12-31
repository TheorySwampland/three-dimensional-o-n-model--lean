module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Cost.Terms
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Frame.Pivot.Result
import Mathlib.Tactic.Positivity

/-! Compare canonical readings pointwise on every slice where the two directional prices hold. -/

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

open Filter MeasureTheory
open scoped Topology
variable {D₁ D₂ t₁ t₂ K₁ K₂ r : ℝ}

variable [TopologicalSpace.SeparableSpace H]

theorem point (d : Size C h L A) (hj : j ∈ patch) (m : Terms G (ξ T) n C B γ L)
    (d₁ : Rates G ξ T D₁ K₁ L t₁) (d₂ : Rates G (fun _ => G.vacuum) 0 D₂ K₂ L t₂)
    (hf : Rim n C h F) (he : Rim n C h E) (hi : F ⊆ E) (hv : E ⊆ Physical.hull (radius j))
    (hw : ball p (1000*L) ⊆ ball 0 10) (hp : orbit j • E \ orbit j • F ⊆ closedBall p (2*L))
    (hz : orbit j • E \ orbit j • F ⊆ closedBall z (C*h))
    (ha : |a| ∈ Icc (1/2:ℝ) 10) (hb : |b| ∈ Icc (1/2:ℝ) 10) (hl : 2*L ≤ l)
    (hx : Shoulder C h l a b z (face e (orbit j • F) (orbit j • E))
      (face e (orbit j • E) (orbit j • F)) f k)
    (hu : 0 ≤ u) (hd : Toll (ξ T) 𝓜 a b L t₁ u u)
    (hu' : 0 ≤ v) (hd' : Toll G.vacuum 𝓜 a b L t₂ v v) :
    |value G (ξ T) j E - value G (ξ T) j F| ≤
      error B γ A L (D₁+D₂) + multiplier*(u+v) +
        (balance G (ξ T) (ball p (1000*L)) (orbit j • E) -
          balance G (ξ T) (ball p (1000*L)) (orbit j • F)) := by
  rw [← split]
  have h₁ := price_nonneg d d₁.source.pos hu
  have h₂ := price_nonneg d d₂.source.pos hu'
  have hm := m.ready j hj
  rcases (orbit j • E \ orbit j • F).eq_empty_or_nonempty with hn|hn
  · rw [← smul_set_sdiff₀ (orbit_pos hj).ne'] at hn
    have h : E = F := Subset.antisymm (fun y hy => by
      by_contra hne
      have hy' : orbit j • y ∈ orbit j • (E \ F) := ⟨y,⟨hy,hne⟩,rfl⟩
      rw [hn] at hy'
      exact hy'.elim) hi
    rw [h,sub_self,abs_zero,sub_self,add_zero]
    have hp' := d.small.1
    have hB := m.const
    exact add_nonneg (by positivity) (mul_nonneg (by norm_num) (add_nonneg h₁ h₂))
  apply reading d hj hm m.bank m.const m.power m.rate hf he hi hv d₁.source.vacuum
    d₂.source.vacuum h₁ h₂ hw hp hn
  intro hy
  exact ⟨site d hj hm d₁.source (tariff d₁.source) d₁.arm hf he hi hv hp hn hz ha hb
      hl hx hu hd hy,
    site d hj hm d₂.source (tariff d₂.source) d₂.arm hf he hi hv hp hn hz ha hb
      hl hx hu' hd' hy⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Cost
end
