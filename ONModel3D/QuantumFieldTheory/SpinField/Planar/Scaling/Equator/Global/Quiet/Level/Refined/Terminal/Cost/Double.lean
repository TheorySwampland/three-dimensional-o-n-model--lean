module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Cost.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Cost.Limit

/-! Conclude the two-cut estimate for the entropy on every selected table. -/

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
    {τ : ℝ × ℝ → ℝ} {Y Z : ℝ × ℝ → Set ℂ} {I : ℝ → Set ℂ}

theorem double (hm : Witness.TableReady G (ξ T)) (hb : Bank G (ξ T))
    (h₁ : ∀ᶠ L in 𝓝[>] (0:ℝ), Rates G ξ T D₁ K₁ L t₁)
    (h₂ : ∀ᶠ L in 𝓝[>] (0:ℝ), Rates G (fun _ => G.vacuum) 0 D₂ K₂ L t₂)
    (hs : Cap.Select.Selected G (ξ T) τ) :
    Double (Slice.entropy G (ξ T) τ) τ := by
  intro n C hc ν hn
  obtain ⟨B,γ,_,hg,hw⟩ := terms hb hm n hc
  obtain ⟨μ,hm',g⟩ := gains hg hn
  have ht := power_tendsto g.exponent
  have h₃ := g.bound C B (pad C) (D₁+D₂) (K₁+K₂) (Ledger.reserve G (ξ T))
  have h₄ := (g.shoulder.and (g.size hc)).and
    ((ht.eventually hw).and ((ht.eventually h₁).and ((ht.eventually h₂).and h₃)))
  obtain ⟨a,ha,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h₄
  refine ⟨2*μ,hm',2,by norm_num,μ/2,half_pos g.pos,a/2,half_pos ha,?_⟩
  intro h₀ hh l hl F E hf he c θ hθ
  obtain ⟨I,di,dj⟩ := c θ hθ
  obtain ⟨⟨hl',d⟩,m,d₁,d₂,hB⟩ := h (show h₀ ∈ Ioo 0 a from
    ⟨hh.1,hh.2.trans_lt (half_lt_self ha)⟩)
  have hL := hl'.trans hl
  exact pair hm hs hf he hθ hh.1 di dj (cut d hθ m d₁ d₂ hL di)
    (cut d hθ m d₁ d₂ hL dj) hB

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Cost
end
