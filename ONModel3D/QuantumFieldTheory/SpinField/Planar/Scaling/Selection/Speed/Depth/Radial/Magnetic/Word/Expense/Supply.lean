module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Production.Transfer

/-! Supply a common stage for every sensor on the physical window. The depth threshold is uniform in its radius and in the direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense

set_option maxHeartbeats 1800000

open Critical Filter Finset Real Reference TreeJet WordJet PowerSeries
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (extentBox)
open Layout (budget)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Carrier.Tier (Respects)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Recovery.Letter (Sensor)
open Meet.Mixing (mean)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {U : ℤ → Expansion ℕ A X}
    {s j m k p L : ℕ} {K : Channel (width m) A}
    {β : Group3 →* Equiv.Perm A} {l : Filter ℕ} {N : ℕ → ℕ}
    {ν : State} {ε : ℝ}
local notation "B" => budget m 1

def Available (w : Price ν m ε) (hc : Meet.Mixing.Interior K)
    (β : Group3 →* Equiv.Perm A) (U : ℤ → Expansion ℕ A X) (k : ℕ) (D : ℝ)
    (s j : ℕ) :=
  ∀ h : Baseline U s (-(j:ℤ)), ∀ x : X, ‖x‖ ≤ 1 →
    ∀ L ≥ 1, ∀ Y : Sensor A 0 L, Carrier.Spin.Covariant β (Carrier.reader Y) →
      Measured (S := box (extentBox m j)) Y ν (TreeJet.table (U := U) h (box (extentBox m j)) x) →
      Stage w hc β j k L (Arm.test ε k j) (exp (-(D+10)*j))
        (TreeJet.table (U := U) h (box (extentBox m j)) x)

omit [Nonempty A] in
theorem stages (w : Price ν m ε) (hp : Production l N K U)
    (hc : Meet.Mixing.Interior K) (hr : Respects β K) (hi : Internal l N β U)
    (k : ℕ) (D : ℝ) :
    ∀ᶠ a in late l N, Available w hc β U k D a.1 a.2 := by
  filter_upwards [hp.transferable B k w.positive w.tolerance w.small (D+10),
    later_iff.mpr (hi.finite k B),late_high.eventually (eventually_ge_atTop 1)]
    with a ht hv hj h x hx L hL Y hY hy
  refine ⟨hL,(exp_pos _).le,⟨Y,hY,hy⟩,hr,?_,ht h x hx _⟩
  intro z hz
  exact invariant_table x h (hv _ (Layout.window_le m 1 hj) z hz x hx)

omit [Nonempty A] in
theorem table_measured {n : ℤ} {q : Letters A} {S : Finset Site}
    (h : Baseline U s n) (x : X)
    (h₀ : Profile.base ∘ Profile.test U s n (S := S) = mean q S)
    {Y : Sensor A 0 L} (hy : (Carrier.reader Y).draw ν = q) :
    Measured Y ν (table h S x) := by
  intro y
  rw [hy]
  let f (z : ↥S → A) := if z = y then (1:ℝ) else 0
  have he : (table h S x).mass f = mean q S f := by
    rw [table_mass]
    exact congrFun h₀ f
  simpa only [Model.mass,mean,f,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
    using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense
end
