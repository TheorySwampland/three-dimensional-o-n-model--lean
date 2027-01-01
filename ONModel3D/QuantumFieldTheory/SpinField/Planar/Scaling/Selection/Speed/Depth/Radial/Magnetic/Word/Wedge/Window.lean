module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the same ring forecasts for the small antisymmetric area and the exterior comparisons. Only the latter need the full adjustable error exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge

open Critical hiding halfTurn
open Finset Reference TreeJet WordJet PowerSeries Expense
open Stress.Fixed.Construction.Mesh.Root
open Block (width center)
open Survey (thickness extentBox)
open Layout (smallBox budget outer)
open Recovery.Letter.Restart.Symmetry (Group3)
open Letter.Packet.Field.Annulus.Symmetry (halfTurn)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open Selection.Observation.Estimate
open TreeJet.Elevation (height)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {m j d b t r L k n : ℕ} {K : Channel (width m) A} {p : Site}
    {β : Group3 →* Equiv.Perm A} {e : Group3 → Equiv.Perm I}
    {ν : State} {M N Z γ δ η ε : ℝ}
local notation "B" => budget m 1
local notation "R" => Layout.report m j d p
local notation "W" => StateSpace A m j
variable {P : TreeJet.Kernel (Expense.StateSpace A m j) I}
    {V : TreeJet.Kernel (Expense.StateSpace A m j) J} {Q : TreeJet.Model (Expense.StateSpace A m j)}
    {f : Fin 2 → I → Direction} {hc : Meet.Mixing.Interior K}
    {w : Expense.Price ν m ε} {h : Expense.Position m j d p} {u : Expense.Position m j r p}
local notation "O" => Expense.Report A m j d p
local notation "U" => Expense.Report A m j r p
local notation "T" => h.read hc
local notation "Y" => u.read hc

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]

open Filter Real
open scoped Topology

variable {X Y₀ : Family A m j p} {v : Fin 2 → J → Direction}
    {α C D σ : ℝ} {e' : Group3 → Equiv.Perm J}

set_option maxHeartbeats 1200000 in
omit [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem MeasuredFamily.forecast
    (a : MeasuredFamily hc β Q k L ν γ (exp (-(D+10)*j)) ε P f X)
    (h : Expense.Position m j d p) :
    Expense.Forecast h hc β Q k γ (exp (-D*j)) P f (X d h) (scale ν L d j ε) 1 := by
  have he : exp (-(D+10)*j) * exp (10*j) = exp (-D*j) * 1 := by
    rw [mul_one,← exp_add]; congr 1; ring
  obtain ⟨hv,hu⟩ := a d h
  exact ⟨hv.colored,hu,fun hz i => (hv.away hz i).trans_eq he,fun i => (hv.own i).trans_eq he⟩

def Projection (_w : Expense.Price ν m ε) (hc : Meet.Mixing.Interior K)
    (β : Group3 →* Equiv.Perm A) (j k L : ℕ) (γ D Z a σ : ℝ)
    (Q : Model (StateSpace A m j)) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] {p : Site} {d : ℕ} (h : Expense.Position m j d p),
    exp (a*j) ≤ d →
    ∀ {P : Kernel (StateSpace A m j) I} {V : Kernel (StateSpace A m j) J}
      {e : Group3 → Equiv.Perm I} {e' : Group3 → Equiv.Perm J}
      {f : Fin 2 → I → Direction} {v : Fin 2 → J → Direction},
    Input hc β j p P e → Input hc β j p V e' → Colored e k f → Colored e' k v →
    (∀ i z, testNorm k γ (f i z) ≤ Z) → (∀ i z, testNorm k γ (v i z) ≤ Z) →
    ∃ x y : Fin 2 → Expense.Report A m j d p → Direction,
      Expense.Forecast h hc β Q k γ (exp (-D*j)) P f x (scale ν L d j ε) 1 ∧
      Expense.Forecast h hc β Q k γ (exp (-D*j)) V v y (scale ν L d j ε) 1 ∧
      ∀ i, area Q (h.read hc) k γ (x i) (y i) ≤ exp (-σ*j) * unit ν L d^2

set_option maxHeartbeats 2000000 in
theorem uniform (a : Growth ν α C) (k : ℕ) {b₀ : ℝ} (hb₀ : 0 < b₀)
    (hc : Meet.Mixing.Interior K) (β : Group3 →* Equiv.Perm A) :
    ∃ ε₀ > (0:ℝ), ∃ σ > (0:ℝ), ∀ ε ≤ ε₀, ∀ w : Expense.Price ν m ε,
      ∀ Z : ℝ, 0 ≤ Z → ∀ᶠ j : ℕ in atTop, ∀ D : ℝ, 14+2*log (width m) ≤ D →
      ∀ L : ℕ, ∀ γ : ℝ, 0 < γ → ∀ Q,
        Expense.Stage w hc β j k L γ (exp (-(D+10)*j)) Q →
        TreeJet.StableLaw K (Layout.budget m 1) j k γ (tolerance k) (exp (-(D+10)*j)) Q →
        Projection w hc β j k L γ D Z b₀ σ Q := by
  obtain ⟨ε₀,hε,σ,hσ,hu⟩ := decay a k (k+1) le_rfl _ hb₀
  obtain ⟨N,hN,hU⟩ := Single.prediction_bound a
  obtain ⟨M,hM⟩ := make_forward a.free
  refine ⟨ε₀,hε,σ,hσ,?_⟩
  intro ε he w Z hz
  filter_upwards [hu ε he m M N w.W (zero_le_one.trans hM.1) hN.le (zero_le_one.trans w.bound),
    w.late Z] with j hj hs D hD L γ hγ Q ha ht I J _ _ p d h hd P V e e' f v hp hv hf hv' h₁ h₂
  obtain ⟨X,hX⟩ := family ha hs hp hf hz h₁
  obtain ⟨Y₀,hY⟩ := family ha hs hv hv' hz h₂
  refine ⟨X d h,Y₀ d h,hX.forecast h,hY.forecast h,fun i => ?_⟩
  have hd' : exp (-(D+10)*j) ≤ exp (-(24+2*log (width m))*j) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hD]) (Nat.cast_nonneg _))
  have hh := hj p L ha.level _ hd' _ (sequence ha ht hU hM hγ hX hY i) d h hd
  simpa only [costs,previous_succ] using hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge
end
