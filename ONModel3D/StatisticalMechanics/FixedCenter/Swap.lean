module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Split

/-! Interchanging the two directional blocks, center-plane/twoblock.md,
lines 14–26. The complementary squared radius has the reflected prior,
which need not coincide with the original prior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter

open MeasureTheory
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial
open scoped unitInterval

variable {N : ℕ+} {A : Finset (Fin N)} {i j : Fin N} (D : Split A i j)

theorem swap_law :
    (sphereLaw N).map (Prod.swap ∘ D.coord) =
      ((D.prior.map unitInterval.symm).prod (D.Q.μ.prod D.P.μ)).map (assemble D.Q D.P) := by
  have hp := unitInterval.continuous_symm.measurable.measurePreserving D.prior
  have hs := hp.prod (Measure.measurePreserving_swap (μ := D.P.μ) (ν := D.Q.μ))
  rw [← Measure.map_map measurable_swap D.cont.measurable, D.law,
    Measure.map_map measurable_swap (continuous_assemble D.P D.Q).measurable, ← hs.map_eq,
    Measure.map_map (continuous_assemble D.Q D.P).measurable hs.measurable]
  apply congrArg (fun f : I × D.P.Ω × D.Q.Ω → Coords =>
    (D.prior.prod (D.P.μ.prod D.Q.μ)).map f)
  funext p
  rcases p with ⟨u, a, b⟩
  simp only [Function.comp_apply, Prod.map_apply, Prod.swap_prod_mk, assemble,
    unitInterval.coe_symm_eq, sub_sub_cancel]

def swap : Split Aᶜ j i where
  P := D.Q
  Q := D.P
  prior := D.prior.map unitInterval.symm
  coord := Prod.swap ∘ D.coord
  cont := continuous_swap.comp D.cont
  left := D.right
  right s t := by rw [compl_compl]; exact D.left s t
  fst := D.snd
  snd := D.fst
  law := swap_law D

theorem swap_P : (swap D).P = D.Q := rfl

theorem swap_Q : (swap D).Q = D.P := rfl

theorem swap_prior : (swap D).prior = D.prior.map unitInterval.symm := rfl

theorem swap_coord (s : Spin N) : (swap D).coord s = (D.coord s).swap := rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter
end
end
