module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Shifted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Initial
import Mathlib.Tactic.Abel

/-! Symmetrize the step of a difference of potentials and center the
new input. This yields the layer conditions for the expansion, with
no loss in the exponential rate of the translation differences. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier

open MeasureTheory Reference
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Feedback (summed)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m k n : ℕ} {p q p' q' : Letters A} {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A}
    {f g f' g' w : ∀ r, Word A r → ℝ} {c C d D d' D' b B : ℝ}

theorem symmetric_step (hK : Respects β K) (hp : Symmetric β p) (hq : Symmetric β q)
    (hp' : Symmetric β p') (hq' : Symmetric β q') (hh : Homogeneous q) (hh' : Homogeneous q')
    (h₁ : ∀ V x, 0 < entries p V x) (h₂ : ∀ V x, 0 < entries q V x)
    (h₃ : ∀ V x, 0 < entries p' V x) (h₄ : ∀ V x, 0 < entries q' V x) (hs : K.push q = q')
    (hk : 1 ≤ k) (hn : 1 ≤ n) (hc : 0 < c) (hd : 0 < d) (hd' : 0 < d') (hb : 0 < b)
    (hf : Decays p (2*k) d D f) (hg : Decays q (2*k) d D g)
    (hf' : Decays p' (2*k) d' D' f') (hg' : Decays q' (2*k) d' D' g')
    (hw : Decays q' (2*n) b B w)
    (ht : Couple.Shifts hh' (2*k) c C (summed q' (Relative.variation p' q' f' g') -
      (advance hh h₂ hs (summed q (Relative.variation p q f g)) + summed q' w))) :
    let v := Relative.variation p q (average β f) (average β g)
    let v' := Relative.variation p' q' (average β f') (average β g')
    let z := zeroMean q' (average β w)
    Spin.Admissible β q' (2*n) b (B+B) z ∧
      Couple.Shifts hh' (2*k) c C (summed q' v' - (advance hh h₂ hs (summed q v) + summed q' z)) := by
  intro v v' z
  have hv : v = average β (Relative.variation p q f g) := variation_average hp hq f g
  have hv' : v' = average β (Relative.variation p' q' f' g') := variation_average hp' hq' f' g'
  have hwm := hq'.average_decays h₄ (by omega) hw
  have ht' := hq'.project_shifts hK h₄ hk hc ht
  rw [map_sub,map_add,hq.project_advance hK hq',hq'.project_summed hK h₄ hn hb hw,
    hq.project_summed hK h₂ hk hd (variation_decays h₁ h₂ (by omega) hf hg),
    hq'.project_summed hK h₄ hk hd' (variation_decays h₃ h₄ (by omega) hf' hg'),← hv,← hv'] at ht'
  refine ⟨(average_input hq' hh' h₄ hn hb hw).1,?_⟩
  have hconst : Couple.Shifts hh' (2*k) c 0 (summed q' (average β w) - summed q' z) := by
    obtain ⟨u,hu⟩ := zeroMean_sum hb hn hwm
    change Couple.Shifts hh' (2*k) c 0 (summed q' (average β w) - summed q' (zeroMean q' (average β w)))
    rw [hu]
    exact constant_shifts _ (by omega) u
  have he := Couple.Shifts.add hc hk ht' hconst
  rw [add_zero,show summed q' v' - (advance hh h₂ hs (summed q v) + summed q' (average β w)) +
      (summed q' (average β w) - summed q' z) = summed q' v' - (advance hh h₂ hs (summed q v) + summed q' z)
      by abel] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier
end
