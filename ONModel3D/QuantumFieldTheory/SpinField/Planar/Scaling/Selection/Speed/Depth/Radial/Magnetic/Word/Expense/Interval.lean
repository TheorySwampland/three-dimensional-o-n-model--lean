module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.WindowCost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Uniform
import Mathlib.Tactic.Positivity

/-! At every usable depth either the sparse magnetic forecast or a finite initial bound applies, uniformly over all physical realizations of the word. -/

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

theorem interval (ha : Growth ν α C) (hb : 1 < width m)
    (hc : Meet.Mixing.Interior K) (h₀ : 1 ≤ C₀)
    (hp : Production l N K U) (hi : Internal l N β U)
    (hr : Respects β K) (hf : Marked β mark)
    (hbase : ∀ s n, Baseline U s n) (hco : ∀ s n, Consistent U s n)
    (hq : ∀ s n T, Profile.base ∘ Profile.test U s n («S» := T) = mean (q s n) T)
    (hbd : ∀ i T y, Meet.BoundedCoeff l (U i T y))
    (g k n : ℕ) (hη : 0 < η) :
    ∃ R ≥ (1:ℝ), ∀ᶠ s in l, ∀ j ≤ N s, ∀ L ≥ 1, ∀ P : Sensor A 0 L,
      Carrier.Spin.Covariant β (Carrier.reader P) →
      (Carrier.reader P).draw ν = q s (-(j:ℤ)) →
      ∀ w, Record K g j w →
      (∀ i : Index w, leg ν ((w.get i).2.1*width L) ≤ C₀*Real.sqrt
        (Survey.referenceMass (K := K) (g := g) (H := thickness 4 j)
          mark w (q s (-(j:ℤ))) i) * leg ν L) →
      ∀ x, ‖x‖ ≤ 1 → Survey.Paid K (shell m g (thickness 4 j)) mark w U s (-(j:ℤ))
        (q s (-(j:ℤ))) x k n (R*exp (η*j)) := by
  obtain ⟨M,hM,hm⟩ := marker_bound mark
  obtain ⟨v⟩ := price ha hb (rate_pos hη n)
  obtain ⟨d,hd⟩ := depth v hp hc hi hr g k n C₀ M
  obtain ⟨R,hR,he⟩ := Fixed.uniform K g mark hbd hbase d k n (exponent v.C C₀ M m)
  refine ⟨R,hR,?_⟩
  filter_upwards [hd,he] with s hd he j hj L hL P hP hq' w hw hs x hx
  rcases lt_or_ge j d with hh|hh
  · have hv := he j hh w hw x hx (q s (-(j:ℤ)))
      (initial_floor hw v h₀ hM (hq s _ _) hL hs)
    exact Fixed.increase hv (le_mul_of_one_le_right (zero_le_one.trans hR)
      (one_le_exp_iff.mpr (mul_nonneg hη.le (Nat.cast_nonneg _))))
  have hv := (hd j (mem_Icc.mpr ⟨hh,hj⟩)).paid hw hM hm hf h₀
    (hbase s _) (hco s _) (hq s _) hL P hP hq' hs x hx
  rw [rate_paid] at hv
  exact Fixed.increase hv (le_mul_of_one_le_left (exp_pos _).le hR)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense
end
