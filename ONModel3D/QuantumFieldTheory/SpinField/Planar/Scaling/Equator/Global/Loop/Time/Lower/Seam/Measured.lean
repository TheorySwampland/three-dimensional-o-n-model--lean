module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Seam.Strict
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Enlargement
import Mathlib.Tactic.Linarith

/-! Recovery from the measured price of a gap at one common placement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Seam

open Filter Set Metric
open UniqueCFT.Geometry.Wedge UniqueCFT.Modular.Inclusion UniqueCFT.Entropy
open UniqueCFT.Entropy.Pulse UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {N : Net H} {Ω : H} {R r : ℝ}
    {A B X Y D P : Set ℂ}

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact (test)

variable {U : Ultrafilter ℕ} {V : Filter Light.Index} [V.NeBot] {t : ℕ → ℝ}

/-- The positive reading uses an intermediate open region around the compact target.
The retained window may be merely measurable and may have several components. -/
theorem measured [TopologicalSpace.SeparableSpace H]
    (ht : Tendsto t U atTop) (hV : V ≤ Light.mesh U)
    (hΩ : ‖G.vacuum‖ = 1) (hm : PlanarLocal (planeNet G.net))
    (hpair : Pairs G.vacuum (planeNet G.net) t V)
    (hen : Enlargement G.vacuum (planeNet G.net) t V)
    (ha : IsOpen A) (hA : Sweep.Window A) (hp : IsOpen P) (hn : P.Nonempty) (hs : P ⊆ A)
    (hx : IsOpen X) (hX : Sweep.Window X) (hne : X.Nonempty)
    (hd : Disjoint (closure X) (closure A))
    (hsmall : ∀ B Y : Set ℂ, IsOpen B → closure B ⊆ A → IsOpen Y → Sweep.Window Y →
      closure Y ⊆ X → ∀ ε : ℝ, 0 < ε →
      ∃ D Z : Set ℂ, IsOpen D ∧ B ⊆ D ∧ D ⊆ A ∧ Sweep.Window Z ∧ closure Z ⊆ P ∧
        ∃ ω : ℕ → Circle × ℂ, (∀ i, (ω i).2 ∈ cell) ∧
          ∀ᶠ p in Light.mesh U, Light.Patch.cost (test t ω Y) (test t ω D) p -
            Light.Patch.cost (test t ω Y) (test t ω Z) p ≤ ε) :
    planeNet G.net A = planeNet G.net P := by
  let I (Y B : Set ℂ) := mutualInfo G.vacuum (planeNet G.net Y) (planeNet G.net B)
  have hfi := hpair.finite hV ht hΩ hx hX ha hA hd
  refine recover hΩ hm ha hp hn hs hx hX.bounded hne
    (hd.symm.mono subset_closure subset_closure) hfi ?_
  intro B Y hb hi hy hj
  have hY : Sweep.Window Y := ⟨hy.measurableSet,hX.bounded.subset (subset_closure.trans hj)⟩
  have hP : Sweep.Window P := ⟨hp.measurableSet,hA.bounded.subset hs⟩
  change I Y B ≤ I X P
  by_contra! hbad
  let ε := (I Y B - I X P)/4
  have hε : 0 < ε := by unfold ε; linarith only [hbad]
  obtain ⟨D,Z,hod,hbd,hda,hZ,hz,ω,hω,hcost⟩ := hsmall B Y hb hi hy hY hj ε hε
  have hD : Sweep.Window D := ⟨hod.measurableSet,hA.bounded.subset hda⟩
  have hsep := hd.mono (hj.trans subset_closure) (closure_mono hda)
  have hf := hpair.finite hV ht hΩ hy hY hod hD hsep
  have h₀ : I Y B ≤ I Y D := hf.mutual_mono hΩ (hm.isotone hbd)
  have h₁ := (hpair ω hω hy hY hod hD hsep).lower (Light.Patch.positive _ _)
    (Light.Patch.normalized _ _) hf (sub_lt_self _ hε)
  have h₂ := hen.upper hpair hV ht hΩ hω hY hZ hx hX hp hP hj hz
    (hd.mono_right (closure_mono hs)) (lt_add_of_pos_right _ hε)
  obtain ⟨p,h₁',h₂',hc⟩ := (h₁.and (h₂.and (hcost.filter_mono hV))).exists
  change I Y D - ε < Light.Patch.cost (test t ω Y) (test t ω D) p at h₁'
  change Light.Patch.cost (test t ω Y) (test t ω Z) p < I X P + ε at h₂'
  unfold ε at h₁' h₂' hc
  linarith only [hbad,h₀,h₁',h₂',hc]

end Seam

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
