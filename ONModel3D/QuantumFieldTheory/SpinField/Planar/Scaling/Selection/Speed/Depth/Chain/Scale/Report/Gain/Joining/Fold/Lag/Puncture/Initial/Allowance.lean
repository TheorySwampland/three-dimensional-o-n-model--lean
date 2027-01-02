module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Initial.Stage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Iterate the true odd prediction on the common domain. Only the starting cost depends on the polynomial thickness. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Initial

open Critical hiding halfTurn
open Filter Finset Real Reference TreeJet WordJet PowerSeries
open Stress.Fixed.Construction.Mesh.Root
open Block (width center)
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart.Symmetry (Group3)
open Letter.Packet.Field.Annulus.Symmetry (halfTurn)
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Carrier.Tier (Respects)
open Equator.Window.Ramp.Budget.Plan.Scale (State leg leg_pos)
open Relay.Layout (Placed domain)
open Expense (Price Colored Commutes action)
open TreeJet.Elevation (height)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : State} {m L N j d a k B : ℕ} {K : Channel (width m) A}
    {p : Site} {ε γ η M Z : ℝ} {β : Group3 →* Equiv.Perm A}
    {Q : Model (↥(domain m j) → A)} {w : Price ν m ε} {hc : Meet.Mixing.Interior K}

section

open Meet.Reading (project)

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem same_letter {U V : Finset Site} (h : U ⊆ V) (b : Equiv.Perm A)
    (x : ↥V → A) : project h (Expense.flip b ↥V x) = Expense.flip b ↥U (project h x) :=
  rfl

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem read_action {U V : Finset Site} (h : U ⊆ V) (b : Equiv.Perm A) :
    Commutes (Relay.Layout.read A h) (Expense.flip b ↥V) (Expense.flip b ↥U) := by
  intro x z
  by_cases he : project h x = z <;> simp [Relay.Layout.read,Kernel.reveal,same_letter,he]

variable [Nonempty A] (s : Stage w hc β N j k L B γ η Q)
include s

set_option maxHeartbeats 1200000 in
theorem Stage.start (h : Placed m N j d p) (hp : p ∈ domain m j)
    {f : Fin 2 → A → Direction}
    (hf : Colored (fun g => β g) k f) (hz : 0 ≤ Z) (hb : ∀ i x, testNorm k γ (f i x) ≤ Z) :
    ∃ u : Fin 2 → Expense.Report A m (j^N) d p → Direction,
      Colored (action β (TreeJet.Layout.report m (j^N) d p).2) k u ∧
      ∀ i, Prediction Q k γ ↑(TreeJet.Layout.outer m (j^N) d p) (h.sample hc)
        (fun x => f i (x ⟨p,hp⟩)) (u i) (3*Z) (η*(3*Z)) := by
  have ht : ({p} : Finset Site) ⊆ TreeJet.Layout.inner m (j^N) d p :=
    singleton_subset_iff.mpr ((position s.exponent h).offset (by simp))
  have hh : ({p} : Finset Site).card ≤ j*Entry.cost N j := by
    rw [card_singleton,Entry.cost]
    exact Nat.mul_pos h.positive (pow_pos h.positive _)
  have ha := h.reveal hc ht s.budget s.transfer hh
  let v (i : Fin 2) (z : ↥({p} : Finset Site) → A) := f i (z ⟨p,mem_singleton_self _⟩)
  have hv : Colored (action β {p}) k v :=
    fun g hg i z => hf g hg i (z ⟨p,mem_singleton_self _⟩)
  let R := Relay.Layout.read A (h.fits ht)
  have h₀ (i : Fin 2) (z) : testNorm k γ (v i z) ≤ Z := hb i _
  refine ⟨fun i => Q.predict (h.sample hc) R k γ w.δ (v i),
    hv.step s.symmetric (fun _ hg => Expense.sample_action s.respects hg _)
      (fun g _ => read_action _ (β g)) _ _,fun i => ?_⟩
  refine ⟨?_,fun y => Q.predict_bound _ _ w.tolerance.le w.small _ (h₀ i) y (ha.positive y)⟩
  have h₁ := ha.paired w.tolerance.le w.small s.tolerance (v i) hz (h₀ i)
  have he : TreeJet.report R (v i) = fun x => f i (x ⟨p,hp⟩) :=
    Kernel.report_reveal _ _
  rw [← he]
  exact h₁.mono (Set.Subset.refl _) le_rfl
    (mul_le_mul_of_nonneg_left (by linarith only [hz]) s.tolerance)

set_option maxHeartbeats 1200000 in
theorem Stage.raise (h : Placed m N j d p) (v : Placed m N j a p)
    (hs : 16*a ≤ d) (hd : d ≤ 2*w.step*a)
    {u : Fin 2 → Expense.Report A m (j^N) a p → Direction}
    (hu : Colored (action β (TreeJet.Layout.report m (j^N) a p).2) k u)
    (hM : 0 ≤ M)
    (hb : ∀ i z, testNorm k γ (u i z) * leg ν L ≤ M * leg ν (a*width L))
    (i : Fin 2) (z : Expense.Report A m (j^N) d p) :
    testNorm k γ (Q.predict (h.sample hc) (v.sample hc) k γ w.δ (u i) z) * leg ν L ≤
      M * exp (ε*w.q) * leg ν (d*width L) := by
  have hL := leg_pos w.growth.free L
  have h₁ := leg_pos w.growth.free (a*width L)
  have h₂ := leg_pos w.growth.free (height L d)
  have hw := zero_le_one.trans w.bound
  have he := (s.contracts h v hs).predict (by positivity) (hu.odd i)
    (fun y => (le_div_iff₀ hL).mpr (hb i y)) w.tolerance.le w.small z
    ((v.transition h hc (by omega) s.budget s.transfer).positive z)
  refine (mul_le_mul_of_nonneg_right he hL.le).trans ?_
  rw [mul_assoc,div_mul_cancel₀ _ hL.ne',mul_left_comm _ M,mul_assoc M]
  exact mul_le_mul_of_nonneg_left (w.ratio (position s.exponent h)
    (by have := v.room.minimum; omega) hs hd L) hM

end

section

open Expense (ceiling)
variable [Nonempty A] (s : Stage w hc β N j k L B γ η Q)
include s

set_option maxHeartbeats 2000000 in
theorem Stage.path (h : Placed m N j d p) (hp : p ∈ domain m j)
    {f : Fin 2 → A → Direction}
    (hf : Colored (fun g => β g) k f) (hz : 0 ≤ Z) (hb : ∀ i x, testNorm k γ (f i x) ≤ Z) :
    ∃ n : ℕ, w.step^n ≤ d ∧ ∃ u : Fin 2 → Expense.Report A m (j^N) d p → Direction,
      Colored (action β (TreeJet.Layout.report m (j^N) d p).2) k u ∧
      (∀ i, Prediction Q k γ ↑(TreeJet.Layout.outer m (j^N) d p) (h.sample hc)
        (fun x => f i (x ⟨p,hp⟩)) (u i) (ceiling n Z) (η*ceiling n Z)) ∧
      ∀ i z, testNorm k γ (u i z) * leg ν L ≤
        Z * w.start (j^N) * exp (ε*w.q)^n * leg ν (d*width L) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases ht : d / w.step < width m * (32*Survey.thickness 4 (j^N))
    · obtain ⟨u,hu,hg⟩ := s.start h hp hf hz hb
      refine ⟨0,by rw [pow_zero]; have := h.room.minimum; omega,u,hu,?_,?_⟩
      · simpa only [ceiling,pow_one,zero_add] using hg
      intro i z
      rw [pow_zero,mul_one,mul_assoc Z]
      refine (mul_le_mul_of_nonneg_right ((hg i).bound z) (leg_pos w.growth.free _).le).trans ?_
      rw [mul_comm 3,mul_assoc]
      exact mul_le_mul_of_nonneg_left (w.first (position s.exponent h) s.level ht) hz
    let a := d / w.step
    have v := reduced h (Nat.div_le_self _ _) (le_of_not_gt ht)
    have hr : 0 < a := by have := v.room.minimum; omega
    have h₁ : 16*a ≤ d :=
      (Nat.mul_le_mul_right a w.wide).trans (Nat.mul_div_le d w.step)
    have h₂ : d ≤ 2*w.step*a := by
      have hm : d < (a+1)*w.step := (Nat.div_lt_iff_lt_mul
        (by have := w.wide; omega : 0 < w.step)).mp (Nat.lt_succ_self a)
      rw [mul_right_comm]
      exact hm.le.trans (Nat.mul_le_mul_right _ (by omega))
    obtain ⟨n,hn,u,hu,hg,hh⟩ := ih a (by omega) v
    have he : w.step^(n+1) ≤ d := by
      rw [pow_succ']
      exact (Nat.mul_le_mul_left _ hn).trans (Nat.mul_div_le d w.step)
    have hZ : 0 ≤ ceiling n Z := by unfold ceiling; positivity
    have ht' : 4*a ≤ d := by omega
    refine ⟨n+1,he,fun i => Q.predict (h.sample hc) (v.sample hc) k γ w.δ (u i),
      hu.step s.symmetric (fun _ ht => Expense.sample_action s.respects ht _)
        (fun _ ht => Expense.sample_action s.respects ht _) _ _,?_,?_⟩
    · intro i
      have hsub := Finset.coe_subset.mpr ((v.hidden h ht').trans Relay.Layout.nested)
      have h₃ := ((hg i).mono hsub le_rfl le_rfl).advance
        (v.transition h hc ht' s.budget s.transfer) w.tolerance.le w.small s.tolerance
      rw [show ceiling (n+1) Z = 3*ceiling n Z by
        unfold ceiling; rw [pow_succ' _ (n+1),mul_assoc]]
      refine h₃.mono (Set.Subset.refl _) le_rfl ?_
      have := mul_nonneg s.tolerance hZ
      linarith only [this]
    intro i z
    rw [pow_succ,← mul_assoc (Z*w.start (j^N))]
    have := w.start_pos (j^N)
    exact s.raise h v h₁ h₂ hu (by positivity) hh i z

end

section

def Late (w : Price ν m ε) (N j : ℕ) (Z : ℝ) :=
  Z*w.start (j^N) ≤ exp (ε*j) ∧ Z ≤ exp j

theorem late (w : Price ν m ε) (N : ℕ) (Z : ℝ) :
    ∀ᶠ j in atTop, Late w N j Z := by
  let c := Z * 3 * w.C * 3 * width m * 32 * w.step
  filter_upwards [eventually_ge_atTop 1,Expense.polynomial w.positive c (N*4),
    Expense.polynomial one_pos Z 0] with j hj h₁ h₂
  refine ⟨le_trans (le_of_eq ?_) h₁,by simpa using h₂⟩
  rw [Price.start,Survey.thickness,max_eq_right (one_le_pow₀ hj)]
  unfold c
  push_cast
  rw [pow_mul]
  ring

theorem allowance {n : ℕ} (ht : Late w N j Z) (hz : 0 ≤ Z) (h : Placed m N j d p)
    (hn : w.step^n ≤ d) :
    Z*w.start (j^N)*exp (ε*w.q)^n ≤ exp (3*ε*j) ∧
    Expense.ceiling n Z ≤ exp (10*j) := by
  have he : w.q*n ≤ 2*j := by
    change (width m^w.q)^n ≤ d at hn
    rw [← pow_mul] at hn
    have hw := h.room.base
    apply (Nat.pow_le_pow_iff_right hw).mp
    refine hn.trans (h.limit.trans ?_)
    rw [two_mul,pow_add]
    exact Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hw _))
  have hp : (w.q:ℝ)*n ≤ 2*j := by exact_mod_cast he
  have hq : 1 ≤ w.q := by
    by_contra! h'
    have hv := w.jump
    rw [show w.q = 0 by omega,pow_zero] at hv
    omega
  have h₀ := (Nat.le_mul_of_pos_left n hq).trans he
  have h₁ : (1:ℝ) ≤ j := Nat.one_le_cast.mpr h.positive
  have h₂ : (n:ℝ) ≤ 2*j := by exact_mod_cast h₀
  constructor
  · refine (mul_le_mul_of_nonneg_right ht.1 (by positivity)).trans ?_
    rw [← exp_natCast_mul,← exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hp w.positive.le]
  have hx : (3:ℝ)^(n+1) ≤ exp 3 ^ (n+1) :=
    pow_le_pow_left₀ (by norm_num) ((le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp _)) _
  refine (mul_le_mul hx ht.2 hz (by positivity)).trans ?_
  rw [← exp_natCast_mul,← exp_add,exp_le_exp,Nat.cast_add,Nat.cast_one]
  linarith only [h₁,h₂]

variable [Nonempty A]

theorem Stage.forecast (s : Stage w hc β N j k L B γ η Q)
    (h : Placed m N j d p) (hp : p ∈ domain m j)
    {f : Fin 2 → A → Direction} (ht : Late w N j Z)
    (hf : Colored (fun g => β g) k f) (hz : 0 ≤ Z) (hb : ∀ i x, testNorm k γ (f i x) ≤ Z) :
    ∃ u : Fin 2 → Expense.Report A m (j^N) d p → Direction,
      Colored (action β (TreeJet.Layout.report m (j^N) d p).2) k u ∧
      (∀ i, Prediction Q k γ ↑(TreeJet.Layout.outer m (j^N) d p) (h.sample hc)
        (fun x => f i (x ⟨p,hp⟩)) (u i) (exp (10*j)) (η*exp (10*j))) ∧
      ∀ i z, testNorm k γ (u i z) * leg ν L ≤ exp (3*ε*j) * leg ν (d*width L) := by
  obtain ⟨n,hn,u,hu,hg,hw⟩ := s.path h hp hf hz hb
  obtain ⟨h₁,h₂⟩ := allowance ht hz h hn
  exact ⟨u,hu,fun i => (hg i).mono (Set.Subset.refl _) h₂
    (mul_le_mul_of_nonneg_left h₂ s.tolerance),fun i z =>
      (hw i z).trans (mul_le_mul_of_nonneg_right h₁ (leg_pos w.growth.free _).le)⟩

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Initial
end
