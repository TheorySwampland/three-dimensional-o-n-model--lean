module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Buffer.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Buffer.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Buffer.Width
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single integrable bill works for all fillings, local supports
and receivers at the same pair of curvature readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Buffer

open Set Filter MeasureTheory Real Biarc
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open Latitude (widths)
open Strong.Hinge (arc zone Display Paid Priced Average)
open scoped ENNReal RealInnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {l₀ δ K : ℝ}

local notation "𝓜" => planeNet G.net

theorem price (m : Seamless 𝓜) (hl : 0 < l₀) (hd : 0 < δ) (hk : 0 < K) :
    ∃ A ε : ℝ, 0 < A ∧ 0 < ε ∧ ∀ a ∈ Ioc 0 ε, ∀ B > 0, ∀ x : H,
      Vacuum x → Priced x 𝓜 l₀ δ B → Price x 𝓜 a K (A*B) := by
  refine ⟨168*10^60*K,limit l₀ δ,by positivity,limit_pos hl hd,?_⟩
  intro a ha B hb x v h κ κ' hκ hκ'
  have hv := average h hb ha
  obtain ⟨b,hi,hn,hs,he⟩ := hκ.transfer hk hv
  obtain ⟨b',hi',hn',hs',he'⟩ := hκ'.transfer hk hv
  refine ⟨fun r => ENNReal.ofReal (b r) + ENNReal.ofReal (b' r),
    ⟨fun r => b r + b' r,hi.add hi',?_,?_⟩,?_⟩
  · rw [integral_add hi hi']
    exact (add_le_add hs hs').trans (le_of_eq (by ring))
  · exact Eventually.of_forall fun r => ⟨add_nonneg (hn r) (hn' r),
      (ENNReal.ofReal_add (hn r) (hn' r)).ge⟩
  filter_upwards [he,he',ae_restrict_mem (show MeasurableSet widths from measurableSet_Ioo)]
    with r h₁ h₂ hr
  exact control m v ha.1 (short ha).2.1 (short ha).2.2.1
    (hκ.2 r hr).1 (hκ'.2 r hr).1 h₁ h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Buffer
end
