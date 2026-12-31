module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Average
import Mathlib.Tactic.Positivity

/-! Raise the order after fixing the route and the readings. At
each step the input is the group average of the previous report.
The output retains the original private order until the next step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage

open Filter Finset Reference
open Recovery.Letter (Word)
open Carrier.Contact (Words)
open scoped Topology Classical

open Carrier
open Meet.Reading (Hilbert)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Carrier.Balance (NormLE Schedule Charged)
open Carrier.Tier (Route Slim)
open Real (exp)

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m k M C₀ L₀ k₀ : ℕ} {K₀ c₀ d D c C κ : ℝ} {K : Channel (width m) A}
    {r : Route A (Word A m)} {μ : Schedule} {l : Filter ℕ} {z : ℕ → Letters A}
    {hz : ∀ i, Trace.Strict (z i)} {W : ∀ i, Hilbert (z i)}

open Recovery.Letter.Restart.Symmetry (Group3)
open Carrier.Tier (average Symmetric)
open Feedback (summed)

variable {β : Group3 →* Equiv.Perm A}

def Moments (l : Filter ℕ) {z : ℕ → Letters A} (hz : ∀ i, Trace.Strict (z i))
    (W : ∀ i, Hilbert (z i)) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ d > (0:ℝ), ∃ D > (0:ℝ), ∀ᶠ i in l, Slim (hz i) (2*k) d D (W i)

def recycle (β : Group3 →* Equiv.Perm A) {p : Letters A} (hp : Trace.Strict p)
    (X : Hilbert p) : Hilbert p :=
  summed p (average β (canon hp X))

def Updates (β : Group3 →* Equiv.Perm A) (μ : Schedule) (r : Route A (Word A m))
    (K : Channel (width m) A) (l : Filter ℕ) {z : ℕ → Letters A}
    (hz : ∀ i, Trace.Strict (z i)) (W : ∀ i, Hilbert (z i)) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ d > (0:ℝ), ∃ D > (0:ℝ), ∀ᶠ i in l,
    ∀ (a : Homogeneous (z i)) (c : K.push (z i) = z i),
      Recorded μ r (hz i) (2*k) d D
        (W i - Carrier.advance a (hz i) c (recycle β (hz i) (W i)))

def sourceCost (d D : ℝ) := max D (2*D*exp d*(1-exp (-(d/2)))⁻¹)

theorem Recorded.slim {p : Letters A} {hp : Trace.Strict p} {Z : Hilbert p}
    (h : Recorded μ r hp k d D Z) (hk : 1 ≤ k) (hd : 0 < d) :
    Slim hp k d (2*D) Z := by
  have he := steps_of_approximation hp hk hd h.1 0 (fun n _ =>
    ⟨_,Balance.fixed_expand hp _,h.2 n⟩)
  simpa only [Nat.cast_zero,mul_zero,Real.exp_zero,mul_one] using he

theorem Recorded.charged {p : Letters A} {hp : Trace.Strict p} {X : Hilbert p}
    {hh : Homogeneous p} {hs : K.push p = p}
    (h : Recorded μ r hp k d D (X - Carrier.advance hh hp hs (recycle β hp X)))
    (hk : 1 ≤ k) (hd : 0 < d) (hD : 0 < D) (hx : summed p (canon hp X) = X) :
    Charged μ r hh hh hp hp hs k (d/2) (sourceCost d D) (average β (canon hp X)) (canon hp X) := by
  have hu : D ≤ sourceCost d D := le_max_left _ _
  refine ⟨_,((h.slim hk hd).decays hk hd).mono le_rfl le_rfl (le_max_right _ _),?_,?_⟩
  · let Y := Carrier.advance hh hp hs (recycle β hp X)
    change Couple.Shifts hh k (d/2) (sourceCost d D) (summed p (canon hp X) - (Y + (X-Y)))
    rw [hx,show X - (Y+(X-Y)) = 0 by abel]
    have hz := Tier.constant_shifts (d := d/2) hh hk 0
    rw [zero_smul] at hz
    exact hz.mono le_rfl le_rfl (hD.le.trans hu)
  intro n _
  exact ⟨_,(h.2 n).mono (mul_le_mul hu (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_right (half_le_self hd.le) (Nat.cast_nonneg n))))
      (Real.exp_pos _).le (hD.le.trans hu))⟩

theorem Moments.charged (hm : Moments l hz W) (hu : Updates β μ r K l hz W) (hk : 1 ≤ k) :
    ∃ d > (0:ℝ), ∃ D > (0:ℝ), ∀ᶠ i in l,
      ∀ (a : Homogeneous (z i)) (c : K.push (z i) = z i),
        Charged μ r a a (hz i) (hz i) c (2*k) d D
          (average β (canon (hz i) (W i))) (canon (hz i) (W i)) := by
  obtain ⟨d,hd,D,_,hv⟩ := hm k hk
  obtain ⟨e,he,E,hE,hu⟩ := hu k hk
  refine ⟨_,half_pos he,sourceCost e E,hE.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hv,hu] with i hi hj a c
  exact (hj a c).charged (by omega) he hE
    (Contact.summed_canon (hz i) hk (half_pos hd) (hi.decays (by omega) hd))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage
end
