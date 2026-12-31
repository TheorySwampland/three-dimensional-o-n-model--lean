module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Cost.Collect
import Mathlib.Tactic.Linarith

/-! Combine all physical windows and hinge prices on one fixed latitude. -/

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

theorem cut {I J : ℝ → Set ℂ} (d : Size C h L A) (hθ : θ ∈ belt)
    (m : Terms G (ξ T) n C B γ L) (d₁ : Rates G ξ T D₁ K₁ L t₁)
    (d₂ : Rates G (fun _ => G.vacuum) 0 D₂ K₂ L t₂) (hl : 2*L ≤ l)
    (c : Cut n C θ h l I J) :
    Cover (fun r => value G (ξ T) (θ,r) (J r) - value G (ξ T) (θ,r) (I r))
      (total C h L B γ A (D₁+D₂) (K₁+K₂) (Ledger.reserve G (ξ T))) := by
  obtain ⟨u,v,e,hu,hv,arms⟩ := c.arms
  obtain ⟨g,hg,hg',hg₀⟩ := d₁.total u v hu hv e
  obtain ⟨f,hf,hf',hf₀⟩ := d₂.total u v hu hv e
  have hC := zero_lt_one.trans_le d.one
  have hd := mul_pos hC (sq_pos_of_pos d.positive)
  have he := error_nonneg (γ := γ) d m.const (add_nonneg d₁.source.pos d₂.source.pos)
  have hw : L/C ∈ Ioc (0:ℝ) 1 := ⟨div_pos d.small.1 hC,(div_le_iff₀ hC).mpr (by
    linarith only [d.one,d.small.2])⟩
  refine collect hg hf hg' hf' ?_ hw he (mul_nonneg (by norm_num) hd.le)
    (mul_nonneg (by norm_num) m.bank.enough)
  intro a _
  obtain ⟨p,hp,hp'⟩ := Area.slab c.motion hθ d.small d.within hC a
  obtain ⟨w,hw,hw',hw₀⟩ := m.bank.ledger hp c.motion hd
  refine ⟨w,hw,hw',?_⟩
  have hm : MeasurableSet widths := measurableSet_Ioo
  filter_upwards [(ae_restrict_iff' hm).mp hg₀,(ae_restrict_iff' hm).mp hf₀] with r hy ha hr' hr
  obtain ⟨z,i,j,hz,hx⟩ := arms r hr
  have h₁ := hy hr
  have h₂ := ha hr
  have h₃ := c.motion.shape r hr
  have h₄ := c.motion.inside r hr
  have h₅ := point d (show (θ,r) ∈ patch from ⟨hθ,hr⟩) m d₁ d₂ h₃.1 h₃.2 h₄.1
    h₄.2 hp (hp' r hr hr') hz (Integral.curvature hr hu e) (Integral.curvature hr hv e)
    hl hx h₁.1 h₁.2 h₂.1 h₂.2
  rw [abs_of_nonneg (le_max_left _ _)]
  apply max_le
  · exact add_nonneg he (sub_nonneg.mpr (hw (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) hd.le))))
  have h₆ := hw₀ r hr
  unfold view at h₆
  linarith only [h₅,h₆]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Cost
end
