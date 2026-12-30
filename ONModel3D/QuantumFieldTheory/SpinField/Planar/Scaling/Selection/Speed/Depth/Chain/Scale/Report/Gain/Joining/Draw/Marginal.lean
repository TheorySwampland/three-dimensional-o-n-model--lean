module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Deep
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Shared

/-! Apply each finite conditional variation bound to the genuine
complete prefix. The posterior on the second record remains exact. -/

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
open Real (exp)

variable {Ω Θ U V C E : Type} {s m R R' p l L L' n : ℕ}
    {W : Tape Ω Θ U V C E s m R} {t : Θ}
variable {H a d : ℕ} {f : Task s R → ℕ} {r : Sequence s R n}
    {i : Site} {x z : Ω} {e : Task s R}
variable [Fintype Ω] [Fintype Θ] [Nonempty U] [Nonempty V] [MeasurableSpace U] [MeasurableSpace V]
    {J : Joint Ω Θ U V R' R} {u : Letters U} {v : Letters V}
    {F : ∀ k, Word U k → ℝ} {κ D : ℝ}
variable [Fintype C] {δ c : ℝ}

namespace Schedule

variable (h : Schedule W p l t H f r)
    (hw : W.Presents J u v F p l L' L κ D)

local notation "P" => r.process W p l t
local notation "T" => (h.sample hw.complete J.Q)

include h

omit [Nonempty U] [Nonempty V] [MeasurableSpace U] [MeasurableSpace V] in
theorem charge (hg : W.Guarded J p l c D) :
    ∑ j, (P).toll J.Q j ≤ n*(D*(1+(l:ℝ))^3*exp (-(c*l))) := by
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun j _ => h.compatible.toll hg j (h.center j))

include hw

theorem right (ho : H*l ≤ R) {y y' : Word V (8*R)} (hm : Matches y y') (Y : Ω → ℝ) :
    (T y y').right Y = J.posterior v y' Y := by
  have hy : 0 < (P).marginal J.Q y' := by rw [hw.marginal]; exact hw.positive _
  exact ((h.compatible.regular hw.complete).right (h.possible hw ho hm) hy Y).trans
    (hw.posterior r t y' Y)

omit [Nonempty V] in
theorem self [Fintype V] (ht : ∑ j, (P).toll J.Q j ≤ δ)
    (B : ℝ) (hb : 0 ≤ B) (Y : Ω → ℝ) (hy : ∀ x, |Y x| ≤ B) :
    ∑ y, entries v (box (8*R)) y * |(T y y).left Y - J.posterior v y Y| ≤ B*δ := by
  have hv : ∀ y, 0 < (P).marginal J.Q y := fun y => by rw [hw.marginal]; exact hw.positive _
  have hu := (h.compatible.regular hw.complete).self hv hb hy
  simp_rw [hw.marginal,hw.posterior] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left ht hb)

theorem paired (ho : H*l ≤ R) {y y' : Word V (8*R)} (hm : Matches y y')
    (hp : (T y y').prob x z ≠ 0) : Coupled r W x z := by
  have hy : 0 < (P).marginal J.Q y' := by rw [hw.marginal]; exact hw.positive _
  rw [sample,(h.compatible.regular hw.complete).prob (h.possible hw ho hm) hy] at hp
  obtain ⟨hx,hz,he⟩ := Experiment.support hp
  refine ⟨?_,he⟩
  change W.top x = y at hx
  change W.top z = y' at hz
  rwa [hx,hz]

end Schedule

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw
end
