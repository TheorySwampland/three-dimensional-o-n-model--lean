module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Undo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The comparison of exterior letters only needs a common magnetic gap. Replacing one input at a time preserves the full normalized limit in every coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap unitTest)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet RealJet)
open Module MvPowerSeries Finset Filter
open LocalTest (regular blend)
open Selection.Return.Local
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous

open Selection.Return.Local.Response (Moves weigh lower)
open Selection.Return.Local.Pair (jetRead)
open Band (Spectrum)

variable (w : Neutral s) {n N : ℕ}
    (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))
    (u : Fin r → Jet ℂ n)


open Letter.Period.Magnetic.Short (Cloud region origin snap)
open Product (joint)
open Smooth (Available Label batch sites kernel)
open Selection.Return.Local.Response (Settles)
open Letter.Packet.Field.Low (Outer)
local notation "b" => (width m : ℝ)
variable {a M} {q : ℕ} {V : Spectrum s 3} {x : Cloud q}
    {he : Outer v} {z : Level s he 3} (p : Projection z)

variable {t : MvPowerSeries (Fin r) ℝ} {α : ℝ}

theorem outer_drop (ha : Available s) (ht : constantCoeff t = b^(-Δ))
    (hl : Δ < α) (hu : α ≤ 3) {H : Fin r → Test} (hH : Chosen a M V w N H)
    (hx : Function.Injective (origin x)) (f : Fin q → Test) (i : Fin q)
    (hi : V.Above a M α (f i)) (hf : ∀ j, j ≠ i → V.Above a M Δ (f j)) (k : Fin r) :
    Settles (mixed a M t x f (H k)) 0 := by
  obtain ⟨V₄⟩ := ha.2 4 (by norm_num)
  let γ (j : Fin q) := if j = i then α else Δ
  have hγ (j) : γ j ≤ 3 := by
    unfold γ
    split
    · exact hu
    exact hl.le.trans hu
  let Γ : Fin (q+1) → ℝ := Fin.cons 3 γ
  have hh : (∑ _ : Fin q, Δ) < ∑ j, γ j := by
    refine sum_lt_sum (fun j _ => ?_) ⟨i,mem_univ _,?_⟩
    · unfold γ
      split
      · exact hl.le
      exact le_rfl
    simpa only [γ,ite_true] using hl
  refine drop ha ht V₄ hx (γ := Γ)
    (fun j => Fin.cases (by norm_num : (3:ℝ) ≤ 4) (fun j => (hγ j).trans (by norm_num)) j)
    ?_ (Fin.cons (H k) f) ?_
  · simp only [Γ,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
    linarith
  intro j₀
  refine Fin.cases (chosen_above w hH V₄ k) (fun j => ?_) j₀
  change V₄.Above a M (γ j) (f j)
  by_cases hj : j = i
  · subst j
    rw [show γ i = α from ite_eq_left rfl]
    exact hi.enlarge hu _
  rw [show γ j = Δ from ite_eq_right hj]
  exact (hf j hj).enlarge (hl.le.trans hu) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
