module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Word.Physical.Fee
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Word.Physical.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Word.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Assemble the finite straight comparison from a common measurement
of the original rails and the straight line. The two power bounds use
one constant, independent of the chosen speed margin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Word

open Real Set
open Window.Pulse
open Window.Pulse.Rail
open scoped Topology

open UniqueCFT.Entropy.PulseWord UniqueCFT.Entropy.PulseWord.Path

theorem quarter {ε : ℝ} (hε : ε ∈ Ioo (0:ℝ) (1/8)) : ε < 1/4 :=
  hε.2.trans (by norm_num)

/-- Only the original curves, the straight price and finite arm cuts
are inputs. Auxiliary profiles and periods are obtained from the rails. -/
def Raw (α z : ℝ) (e : ℝ → ℝ) (A h : ℝ) (hh : 0 < h) : Prop :=
  ∀ ε : ℝ, ∀ hε : ε ∈ Ioo (0:ℝ) (1/8), ∃ (d : Path → Path → ℝ) (I : Path → ℝ) (G : ℝ → ℝ)
    (a : Ledger G), MergeLaw d ∧ Local (net d I) ∧ Growth (net d I ∘ pulses) ∧
      (∀ m, I (flats m) = 0) ∧ Cuts d e h ∧
      (∀ u p q v : Path, d p q ≤ d (u ++ p) (q ++ v)) ∧
      a.Original (speed hh hε.1 (quarter hε)) I ∧
      a.Line z ∧ (∀ j : ℤ, G (2*2^j) ≤ A * ((2*2^j)^α + (2*2^j)^(-α)))

theorem step_of_raw {α z A h : ℝ} {e : ℝ → ℝ}
    (ha : α ∈ Ioo (0:ℝ) (1/64)) (hh : h ∈ Ioc (0:ℝ) (1/128)) (hA : 0 ≤ A)
    (hr : Raw α z e A h hh.1) : Step α z e (196608*A) h := by
  intro ε hε
  obtain ⟨d,I,G,a,hd,hl,hw,hf,hc,hx,f,hz,hg⟩ := hr ε hε
  refine ⟨d,I,hd,hl,hw,hf,hc,hx,single f ha hh hε hA hg,join f ha hh hε hA hg,?_⟩
  have he := quarter hε
  have hp := f.periods (block_geometry _ hε.1 he) hε.1 he
  have hb := cap (a.retreat hz hp) ha hh.1 hε (by norm_num) hA hg
  intro δ hδ
  obtain ⟨n,w,hn,hr',hq,hℓ,hi⟩ := hb δ hδ
  refine ⟨n,w,hn,hr',hq,hℓ,hi.trans ?_⟩
  have hh₀ := hh.1
  have he₀ := hε.1
  exact mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num : (32:ℝ)*1536 ≤ 196608) hA)
      (by positivity))) le_rfl) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Word
end
