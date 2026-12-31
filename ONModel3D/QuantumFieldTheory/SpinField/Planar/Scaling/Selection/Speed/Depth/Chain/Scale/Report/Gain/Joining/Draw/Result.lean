module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Certificate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Phase.Rank
import Mathlib.Tactic.Positivity

/-! Uniform paired redraws at every requested radius. All constants
are fixed before the records, phase space and coarse box are chosen.
At the initial transition the input alphabet may already be grouped. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw

open Finset Filter Reference
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Carrier.Balance
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Trial (Joint)
open scoped Classical
open Critical (mem_box_norm)
open Critical.Cut (box_subset)
open Real (exp)

theorem draw (s m p : ℕ) {N : ℕ} {κ c D : ℝ} (hN : 0 < N) (hκ : 0 < κ)
    (hc : 0 < c) (hD : 0 ≤ D) :
    ∃ M₀ > (0:ℕ), ∀ M ≥ M₀, ∃ C₀ > (0:ℕ), ∃ L₀ > (0:ℕ),
    ∃ K ≥ (1:ℝ), ∃ c' > (0:ℝ), ∀ {M' L' L l R : ℕ},
    L₀ ≤ L → C₀*L^4 ≤ R → l ≤ 2*L → L ≤ N*l → Ratio (width m) M' M L' L →
    ∀ {Ω Θ U V C E : Type} [Fintype Ω] [Fintype Θ] [Fintype C] [Fintype V]
      [Nonempty U] [Nonempty V] [MeasurableSpace U] [MeasurableSpace V]
      {J : Joint Ω Θ U V (2*width m*R) R} {W : Tape Ω Θ U V C E s m R}
      {u : Letters U} {v : Letters V} {F : ∀ k, Word U k → ℝ},
      W.Presents J u v F p l L' L κ D → W.Guarded J p l c D →
      ∃ T, J.Aligned T L M ∧ J.Draw T u v F L' L M' M (K*(1+(R:ℝ))^3)
        (K*(1+(R:ℝ))^3*exp (-(c'*L))) := by
  obtain ⟨d,_,hd⟩ := Phase.coloring p
  obtain ⟨L₀,hL₀⟩ := eventually_atTop.mp hd
  obtain ⟨K,hK,c',hc',hb⟩ := budget s m κ hN hc hD
  have ht : 0 < threshold s d := lt_of_lt_of_le (show 0 < 8 by decide) (le_max_left _ _)
  refine ⟨threshold s d,ht,?_⟩
  intro M hM
  have hM' := ht.trans_le hM
  refine ⟨10*M,by positivity,max 1 L₀,by positivity,K,hK,c',hc',?_⟩
  intro M' L' L l R hl hr hl' he hratio Ω Θ U V C E _ _ _ _ _ _ _ _ J W u v F hw hg
  have hcol : Coloring p d L := hL₀ L ((le_max_right _ _).trans hl)
  exact certificate hκ hw hg (hratio.fits hM ((le_max_left _ _).trans hl) hl' hr)
    (fun t => hcol.ranked hl' W t) (fun {_} r => hb.cost rfl r) (fun {_} r => hb.mean he r)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw
end
