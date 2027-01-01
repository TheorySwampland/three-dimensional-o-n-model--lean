module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Readout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Cylinder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Cost
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Pay the actual word with its original marginal probabilities. The reference mass has no dependence on the test direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense

set_option maxHeartbeats 1400000

open Critical Filter Finset Real Reference TreeJet WordJet PowerSeries
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Survey (extentBox thickness shell Index Sensed axis)
open Layout (budget diameter)
open Meet.Mixing (mean)
open Meet.Reading (project)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [MeasurableSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m g s j k n : ℕ} {K : Channel (width m) A} {w : List Signal.Mark}
    {U : ℤ → Expansion ℕ A X}
    {mark : Fin 2 → A → ℝ} {q : Letters A}
local notation "Y" => shell m g (thickness 4 j)
local notation "V" => Survey.sites K Y w
local notation "B" => budget m 1
local notation "S" => box (extentBox m j)
local notation "G" => Profile.test U s (-(j:ℤ))
namespace Record
variable (h : Record K g j w) (i : Index w)
    (h₀ : Baseline U s (-(j:ℤ))) (hc : Consistent U s (-(j:ℤ)))
    (x : X)
local notation "a" => w.get i
local notation "D" => (Prod.fst (Prod.snd (w.get i)) : ℕ)
local notation "r" => axis D
local notation "Q" => table h₀ S x
local notation "P₀" => pointKernel (U := box (extentBox m j)) A (Subtype.mk 0 (Position.point (Record.zero h i)))
local notation "P₁" => pointKernel (U := box (extentBox m j)) A (Subtype.mk r (Position.point (Record.axial h i)))
local notation "P₂" => pointKernel (U := box (extentBox m j)) A (Subtype.mk (Prod.fst a) (Position.point (Record.fits h i)))

open Recovery.Letter.Restart.Symmetry (Group3)
variable [Nonempty A]
    {β : Group3 →* Equiv.Perm A} {M R Z : ℝ}
local notation "H" => Real.sqrt (Profile.base (G (Survey.reference K Y mark w i)))
local notation "u" => Survey.singleDraw K Y w i

include h in
theorem marginal (hcount : Census K U s j k n x R)
    (hq : Profile.base ∘ Profile.test U s (-(j:ℤ)) («S» := V) = mean q V) :
    (∑ o, Density.mass u q o * (1+testNorm k 1 (Profile.unitSeries (G (u o)) x))^n) ≤ R := by
  have hs := (h.draw i).widen ((Nat.le_add_right ..).trans h.spare)
  have ht := hcount n (by omega) V h.sites _ hs
  have he (o : Survey.Output Y w A i) : Density.mass u q o = Profile.base (G (u o)) :=
    (congrFun hq _).symm
  simp_rw [he]
  exact ht

include hc in
theorem leg (hcount : Census K U s j k n x R)
    (hq : Profile.base ∘ Profile.test U s (-(j:ℤ)) («S» := V) = mean q V)
    (b : Fund h i β mark Q k n M R Z H) :
    (∑ o, Density.mass u q o * Survey.legCost K Y mark w U s (-(j:ℤ)) x k i o ^ n) ≤
      R^(11*n+3) := by
  have hj : 1 ≤ j := by have := h.large'; omega
  have hv := b.reference (hcount.price h₀ hj _ (h.pair_sensed i) (by omega))
  have ha := b.terminal (hcount.price h₀ hj _ (h.point_sensed i) (by omega))
    (hcount.price h₀ hj _ (h.annulus_sensed i) (by omega))
  have hm := h.marginal i x hcount hq
  have he := h.mass i h₀ hc x hq
  simp_rw [he] at hm ⊢
  have ht : testNorm k 1 (Profile.unitSeries (G (Survey.reference K Y mark w i)) x) ≤
      R^10 := by
    have hp := Real.sqrt_pos.mp b.positive
    rw [Profile.unitSeries,ite_eq_right hp.ne',h.reference i h₀ hc x]
    rwa [Real.sq_sqrt hp.le] at hv
  have hh := cost ((Q).charge_nonneg (h.thin i)) ((Q).charge_total (h.thin i))
    (fun _ => add_nonneg zero_le_one (apply_nonneg ..)) (apply_nonneg ..)
    (fun _ => apply_nonneg ..) b.large hm ht ha
  unfold Survey.legCost
  dsimp only
  simp_rw [h.baseline_draw i h₀ hc x,h.raw i h₀ hc x]
  exact hh

variable {i h}

include hc in
theorem paid (h : Record K g j w) (hR : 8 ≤ R) (hcount : Census K U s j k n x R)
    (hq : Profile.base ∘ Profile.test U s (-(j:ℤ)) («S» := V) = mean q V)
    (b : ∀ i : Index w, Fund h i β mark Q k n M R Z
      (Real.sqrt (Profile.base (G (Survey.reference K Y mark w i))))) :
    Survey.Paid K Y mark w U s (-(j:ℤ)) q x k n (R^(11*n+3)) := by
  refine ⟨?_,fun i => h.leg i h₀ hc x hcount hq (b i)⟩
  have he (o : Survey.Record Y w A) :
      Density.mass (Survey.joint K Y w) q o = Profile.base (G (Survey.joint K Y w o)) :=
    (congrFun hq _).symm
  simp_rw [he]
  exact (hcount n (by omega) V h.sites _ h.joint).trans
    (le_self_pow₀ (by linarith only [hR]) (by omega))

end Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense
end
