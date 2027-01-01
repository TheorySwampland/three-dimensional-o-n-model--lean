module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Depth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Payment
import Mathlib.Tactic.Positivity

/-! Evaluate the series on the measured sensor and identify every denominator with the reference probability supplied at this depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense

set_option maxHeartbeats 1700000

open Critical Filter Finset Real Reference TreeJet WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Carrier.Tier (Respects)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open Recovery.Letter (Sensor)
open Meet.Mixing (mean)
open Survey (shell thickness extentBox Index)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {U : ℤ → Expansion ℕ A X}
    {s j m g k n L : ℕ} {K : Channel (width m) A}
    {β : Group3 →* Equiv.Perm A} {l : Filter ℕ} {N : ℕ → ℕ}
    {ν : State} {ε η α C C₀ M : ℝ} {v : Price ν m ε}
    {q : ℕ → ℤ → Letters A} {mark : Fin 2 → A → ℝ}
    {hc : Meet.Mixing.Interior K} {w : List Signal.Mark}
local notation "Y" => shell m g (thickness 4 j)
local notation "V" => Survey.sites K Y w
local notation "S" => box (extentBox m j)
local notation "G" => Profile.test U s (-(j:ℤ))
local notation "Q" => q s (-(j:ℤ))

theorem Deep.paid (a : Deep v hc β U g k n C₀ M s j) (h : Record K g j w)
    (hm : 1 ≤ M) (hu : ∀ i x, |mark i x| ≤ M) (hf : Marked β mark)
    (h₀ : 1 ≤ C₀) (hb : Baseline U s (-(j:ℤ))) (ht : Consistent U s (-(j:ℤ)))
    (hq : ∀ T, Profile.base ∘ Profile.test U s (-(j:ℤ)) («S» := T) = mean Q T)
    (hL : 1 ≤ L) (P : Sensor A 0 L) (hp : Carrier.Spin.Covariant β (Carrier.reader P))
    (he : (Carrier.reader P).draw ν = Q)
    (hs : ∀ i : Index w, leg ν ((w.get i).2.1*width L) ≤ C₀*
      Real.sqrt (Survey.referenceMass (K := K) (g := g) (H := thickness 4 j) mark w Q i) * leg ν L)
    (x : X) (hx : ‖x‖ ≤ 1) :
    Survey.Paid K Y mark w U s (-(j:ℤ)) Q x k n (exp (ε*j)^(11*n+3)) := by
  obtain ⟨hv,h₁,h₂,ha,hd⟩ := a
  have hr := ha hb x hx L hL P hp (table_measured hb x (hq S) he)
  refine Record.paid (β := β) (h₀ := hb) (hc := ht) (x := x)
    (M := M) (Z := exp (exponent v.C C₀ M m*j)) h h₁ (hd x hx) (hq V) ?_
  intro i
  refine h.fund i hv hm hu hf h₀ h₁ h₂ hr ?_
  have eq : Profile.base (G (Survey.reference K Y mark w i)) =
      Survey.referenceMass (K := K) (g := g) (H := thickness 4 j) mark w Q i :=
    congrFun (hq V) _
  rw [eq]
  exact hs i

omit [MeasurableSingletonClass A] [Nonempty A] in
theorem initial_floor (h : Record K g j w) (v : Price ν m ε)
    (h₀ : 1 ≤ C₀) (hm : 1 ≤ M)
    (hq : Profile.base ∘ Profile.test U s (-(j:ℤ)) («S» := V) = mean Q V)
    (hL : 1 ≤ L)
    (hs : ∀ i : Index w, leg ν ((w.get i).2.1*width L) ≤ C₀*
      Real.sqrt (Survey.referenceMass (K := K) (g := g) (H := thickness 4 j) mark w Q i) * leg ν L)
    (i : Index w) :
    exp (-(exponent v.C C₀ M m)*j) ≤ Real.sqrt (Profile.base (G (Survey.reference K Y mark w i))) := by
  have eq : Profile.base (G (Survey.reference K Y mark w i)) =
      Survey.referenceMass (K := K) (g := g) (H := thickness 4 j) mark w Q i := congrFun hq _
  rw [eq,neg_mul,Real.exp_neg]
  have he := hm.trans (inverse_bound v.growth (zero_le_one.trans h₀) (zero_le_one.trans hm)
    (by have := h.large'; omega) hL (h.distance i) (h.upper i) (hs i))
  exact (inv_le_iff_one_le_mul₀ (exp_pos _)).mpr (by rw [mul_comm]; exact he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense
end
