module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Marginal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Fit

/-! For each phase the likelihood identity and the annular
estimate hold on the same sample. In particular the posterior
error is charged exclusively to the right record. -/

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
open Trial (Matches)
open Real (log exp)

variable {Ω Θ U V C E : Type} {s m R R' p l L L' n : ℕ}
    {W : Tape Ω Θ U V C E s m R} {t : Θ}
variable {H a d : ℕ} {f : Task s R → ℕ} {r : Sequence s R n}
    {i : Site} {x z : Ω} {e : Task s R}
variable [Fintype Ω] [Fintype Θ] [Nonempty U] [Nonempty V] [MeasurableSpace U] [MeasurableSpace V]
    {J : Joint Ω Θ U V R' R} {u : Letters U} {v : Letters V}
    {F : ∀ k, Word U k → ℝ} {κ D : ℝ}
variable [Fintype C] {δ c K A : ℝ} {N : ℕ}

namespace Schedule

variable {a' : ℕ} (h : Schedule W p l t H f r)
    (hw : W.Presents J u v F p l L' L κ D)
    (g : Fits m l H d L' L a' a R' R)

local notation "T" => (h.sample hw.complete J.Q)
local notation "P" => (r.process W p l t)

include h hw g

theorem outer_pair {y y' : Word V (8*R)} (hm : Matches y y')
    (hp : (T y y').prob x z ≠ 0) :
    ∀ j ∉ box (2*R'), Carrier.extend (J.X x) j = Carrier.extend (J.X z) j := by
  have h₀ : H*l ≤ R := by have := g.path_small; omega
  exact h.outer hw g (h.paired hw h₀ hm hp)

theorem score_bound (hκ : 0 < κ) (hb : price n R' R κ D ≤ A) {y y' : Word V (8*R)}
    (hm : Matches y y') (hp : (T y y').prob x z ≠ 0) : |J.adjusted u F L' L t x z| ≤ A := by
  have h₀ : H*l ≤ R := by have := g.path_small; omega
  rw [h.identity hw g hκ (h.paired hw h₀ hm hp)]
  exact (h.difference_bound hw hκ _ _).trans hb

theorem comparison (hκ : 0 < κ) (ht : ∑ j, (P).toll J.Q j ≤ δ) :
    ∃ e : Ω → ℝ, (∀ x, 0 ≤ e x) ∧ J.Q.mean e ≤ δ ∧
      ∀ y y', Matches y y' → (T y y').mean (J.adjusted u F L' L t) ≤
        log (entries v (box (8*R)) y / entries v (box (8*R)) y') + J.posterior v y' e := by
  have h₀ : H*l ≤ R := by have := g.path_small; omega
  have hh := h.compatible.regular hw.complete
  have hv : ∀ y, 0 < (P).marginal J.Q y := fun y => by rw [hw.marginal]; exact hw.positive _
  refine ⟨(P).loss J.Q,(P).loss_nonneg J.Q,(hh.expected_loss _).le.trans ht,?_⟩
  intro y y' hm
  have hm' : Matches y' y := fun _ hi => (hm _ hi).symm
  have hp := hh.comparison (h.possible hw h₀ hm) (h.possible hw h₀ hm') (hv y) (hv y')
  rw [hw.marginal,hw.marginal,hw.posterior] at hp
  refine le_trans ((T y y').mono ?_) hp
  exact fun _ _ he => (h.identity hw g hκ (h.paired hw h₀ hm he)).le

end Schedule

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw
end
