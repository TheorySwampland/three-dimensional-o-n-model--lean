module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Cost.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Slice.Bound

/-! Reinsert the integrable hinge prices after the radial covering estimate. -/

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

variable {f₀ g₁ g₂ : ℝ → ℝ} {ε δ w K X Y : ℝ}

def total (C h L B γ A D K R : ℝ) :=
  4*error B γ A L D + 4*(2*(C*h^2))*(2*R)/(L/C) + multiplier*(K*Integral.weight L)

def Cover (f : ℝ → ℝ) (B : ℝ) :=
  ∃ g : ℝ → ℝ, IntegrableOn g widths ∧ (∫ r in widths, g r) ≤ B ∧
    ∀ᵐ r : ℝ ∂volume.restrict widths, |f r| ≤ g r

theorem collect (h₁ : IntegrableOn g₁ widths) (h₂ : IntegrableOn g₂ widths)
    (k₁ : (∫ r in widths, g₁ r) ≤ K₁*Integral.weight L) (k₂ : (∫ r in widths, g₂ r) ≤ K₂*Integral.weight L)
    (h : Slice.Paid w ε δ K (fun r => max 0 (|f₀ r| - multiplier*(g₁ r+g₂ r))))
    (hw : w ∈ Ioc (0:ℝ) 1) (he : 0 ≤ ε) (hd : 0 ≤ δ) (hk : 0 ≤ K) :
    Cover f₀ (4*ε+4*δ*K/w+multiplier*((K₁+K₂)*Integral.weight L)) := by
  obtain ⟨g,hg,hi,ha⟩ := h.bounds hw.1 hw.2 he hd hk
  refine ⟨fun r => g r + multiplier*(g₁ r+g₂ r),hg.add ((h₁.add h₂).const_mul _),?_,?_⟩
  · change (∫ r in widths, g r + multiplier*(g₁+g₂) r) ≤ _
    rw [integral_add hg ((h₁.add h₂).const_mul multiplier),integral_const_mul]
    simp only [Pi.add_apply]
    rw [integral_add h₁ h₂,add_mul K₁]
    exact add_le_add hi (mul_le_mul_of_nonneg_left (add_le_add k₁ k₂) (by norm_num [multiplier]))
  filter_upwards [ha] with r hr
  exact sub_le_iff_le_add.mp ((le_max_right _ _).trans ((le_abs_self _).trans hr))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Cost
end
