module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Bound.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Mark.Slice.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Mark.Shift.Frame

/-! Read a moving energy coordinate against an arbitrary test in the
same stationary algebra, retaining only its finite coefficient table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Projection

open Critical Reference Module MvPowerSeries Finset
open Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Outer Setup)
open Letter.Period (StationaryCoordinates atRoot_step)
open Letter.Period.Mark.Slice (box_down)
open UniqueCFT.Rigidity.Arc (Jet read_box)
open LocalTest (regular)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r} {he : Outer v} {z : Level s he d}
    (p : Projection z)

theorem formula (i : EnergyIndex v d) (x : Series (Fin r) (regular v.fixed))
    (e : Fin r →₀ ℕ) :
    coeff e (p.row i x) =
      ∑ a ∈ antidiagonal e, p.coefficient i a.1 (term a.2 x) := by
  have h : p.row i = value (p.coefficient i) := by
    apply scalar_ext
    intro y
    apply MvPowerSeries.ext
    intro b
    rw [value_embed]
    rfl
  rw [h,value_coeff]

private theorem box_coeff (i : EnergyIndex v d) (x : Series (Fin r) (regular v.fixed))
    {M : ℕ} (e : Fin r →₀ ℕ) (he : e ∈ Jet.box (Fin r) M) :
    coeff e (p.row i x) =
      coeff e (∑ b ∈ Jet.box (Fin r) M,
        monomial b 1 * evaluate (p.coefficient i b) x) := by
  rw [formula,map_sum]
  simp only [coeff_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  have hb : a.1 ∈ Jet.box (Fin r) M :=
    box_down he ((le_add_of_nonneg_right (show 0 ≤ a.2 from bot_le)).trans_eq
      (mem_antidiagonal.mp ha))
  rw [sum_eq_single_of_mem a.1 hb]
  · rw [coeff_monomial_same,one_mul,evaluate_coeff]
  intro b _ hne
  rw [coeff_monomial_ne hne.symm,zero_mul]

variable (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
    (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F) (M : ℕ)

theorem evaluated (i : EnergyIndex v d) (x : Series (Fin r) (regular v.fixed)) :
    a.eval M (p.row i x) = ∑ b ∈ Jet.box (Fin r) M,
      a.eval M (monomial b 1) * a.eval M (evaluate (p.coefficient i b) x) := by
  have hs : a.eval M (p.row i x) =
      a.eval M (∑ b ∈ Jet.box (Fin r) M, monomial b 1 * evaluate (p.coefficient i b) x) := by
    rw [read_box (a.eval M) (a.eval_tail M),read_box (a.eval M) (a.eval_tail M)]
    exact sum_congr rfl fun e he => by rw [p.box_coeff i x e he]
  simpa only [map_sum,map_mul] using hs

theorem eval_change (i : EnergyIndex v d) (x : Series (Fin r) (regular v.fixed)) :
    a.eval M (p.row i (change s.dynamics.b x)) = a.eval M (p.row i x) := by
  have ht (y : MvPowerSeries (Fin r) ℝ) :
      a.eval M (subst (Letter.step s.dynamics.F) y) = a.eval M y :=
    atRoot_step a.experiment.zero s.dynamics.graph.zero a.centered a.conjugacy M _
  rw [p.evaluated a,p.evaluated a]
  refine sum_congr rfl fun b _ => ?_
  rw [evaluate_change s.dynamics.center,← ht (subst s.dynamics.b _),
    undo (Letter.step_zero s.dynamics.graph.zero) s.dynamics.center s.dynamics.right]

theorem eval_zero {x : Series (Fin r) (regular v.fixed)}
    (hx : ∀ b ∈ Jet.box (Fin r) M, term b x = 0) (i : EnergyIndex v d) :
    a.eval M (p.row i x) = 0 := by
  rw [read_box (a.eval M) (a.eval_tail M)]
  refine sum_eq_zero fun e he => ?_
  have hz : coeff e (p.row i x) = 0 := by
    rw [formula]
    refine sum_eq_zero fun b hb => ?_
    have ht : b.2 ∈ Jet.box (Fin r) M :=
      box_down he (le_add_self.trans_eq (mem_antidiagonal.mp hb))
    rw [hx b.2 ht,map_zero]
  rw [hz,map_zero,zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Projection
end
