module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target.Sources
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Prediction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single exponential bound on the inverse reference amplitude suffices for the terminal signed tests and for interpolation of the prediction error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense

open Critical Filter Finset Real Reference TreeJet
open Recovery.Letter
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Network
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready)
open Contact (Words marks)
open Survey (extentBox thickness shell Index Sensed)
open Meet.Erase (inputs rows)
open Meet.Mixing (mean)
open Layout (budget diameter)
open scoped Classical Topology

variable {A κ : Type} [Fintype A] {m g j : ℕ}
    {K : Channel (width m) A} {w : List Signal.Mark}
    {F : Flow.Frame κ} {b : Book κ} {ε : ℝ}
local notation "Y" => shell m g (thickness 4 j)
local notation "S" => Survey.sites K Y w
local notation "B" => budget m 1
local notation "H" => Entry.cost 1 j

open Equator.Window.Ramp.Budget.Plan.Scale (Growth State leg leg_pos)
open Recovery.Letter.Restart.Symmetry (Group3)
open Selection.Observation.Estimate.Single (leg_le)
variable {ν : State} {L d : ℕ} {α C Z M q₀ C' : ℝ}

def exponent (C M Z : ℝ) (m : ℕ) : ℝ :=
  Z * (C * (3 * width m)) * M + width m

theorem exponent_nonneg (hc : 0 ≤ C) (hm : 0 ≤ M) (hz : 0 ≤ Z) (m : ℕ) :
    0 ≤ exponent C M Z m := by unfold exponent; positivity

theorem inverse_bound (ha : Growth ν α C) (hm : 0 ≤ M)
    (hz : 0 ≤ Z) (hj : 1 ≤ j) (hL : 1 ≤ L)
    (hd : 0 < d) (hu : d ≤ width m * width m^j)
    (hq : leg ν (d * width L) ≤ M * q₀ * leg ν L) :
    Z ≤ exp (exponent C M Z m * (j:ℝ)) * q₀ := by
  have hl := leg_pos ha.free L
  have ht := leg_pos ha.free (d * width L)
  have hc := ha.constant_pos
  have hq' := pos_of_mul_pos_left (ht.trans_le hq) hl.le
  have hv := pos_of_mul_pos_right hq' hm
  have hl' : L ≤ d*width L := (show L ≤ width L by unfold width;omega).trans
    (Nat.le_mul_of_pos_left _ hd)
  have hi : ((d*width L:ℕ):ℝ)/L ≤ 3 * (d:ℝ) := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hL)]
    exact_mod_cast (show d*width L ≤ 3*d*L by
      rw [mul_comm 3,mul_assoc]
      exact Nat.mul_le_mul_left _ (by unfold width; omega))
  have h₁ : Z ≤ Z * (C * (3 * d)) * M * q₀ := by
    apply le_of_mul_le_mul_right _ hl
    refine (mul_le_mul_of_nonneg_left ((leg_le ha hL hl').trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hi hc.le) hq ht.le (by positivity))) hz).trans_eq ?_
    ring
  refine h₁.trans (mul_le_mul_of_nonneg_right ?_ hv.le)
  let U := Z * (C * (3 * width m)) * M
  have hU : 0 ≤ U := by unfold U; positivity
  have h₂ : U ≤ exp (U*j) :=
    (le_mul_of_one_le_right hU (Nat.one_le_cast.mpr hj)).trans
      (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _))
  have h₃ : (width m:ℝ)^j ≤ exp ((width m:ℝ)*j) := by
    rw [mul_comm,Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by positivity)
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) _
  have hd' : (d:ℝ) ≤ width m * (width m:ℝ)^j := by exact_mod_cast hu
  calc
    _ ≤ Z * (C * (3 * (width m * (width m:ℝ)^j))) * M := by gcongr
    _ = U * (width m:ℝ)^j := by unfold U; ring
    _ ≤ exp (U*j) * exp ((width m:ℝ)*j) :=
      mul_le_mul h₂ h₃ (by positivity) (exp_pos _).le
    _ = _ := by rw [← Real.exp_add,← add_mul]; rfl

theorem Record.distance (h : Record K g j w) (i : Index w) :
    0 < (w.get i).2.1 :=
  (Nat.mul_pos (width_pos m) (Nat.mul_pos h.positive h.parcel.gaps.2.1)).trans_le
    (h.parcel.gaps.2.2.2 i).1

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {β : Group3 →* Equiv.Perm A} {q : ℕ → ℤ → Letters A}
    {mark : Fin 2 → A → ℝ} {l : Filter ℕ} {P : ℕ → ℝ} {N : ℕ → ℕ}

theorem denominator (ha : Growth ν α C) (hm : 0 ≤ M) (hz : 0 ≤ Z)
    (hr : ∀ t : F.Tone, ∀ j ≥ Meet.Weight.start C' (F.size t),
      ∀ w, Ready ε t j w → Record K g j (marks b t j w))
    (hs : Contact.Sources ν K g mark β q l F b P N ε C' M) :
    ∃ D ≥ (0:ℝ), ∀ᶠ s in l, ∀ t, F.size t ≤ P s →
      ∀ j ∈ Icc (Meet.Weight.start C' (F.size t)) (N s), ∀ w, Ready ε t j w →
        ∀ i : Index (marks b t j w),
          Z ≤ exp (D*j) * Real.sqrt (Survey.referenceMass (K := K)
            (g := g) («H» := thickness 4 j) mark (marks b t j w) (q s (-(j:ℤ))) i) := by
  refine ⟨exponent C M Z m,exponent_nonneg ha.constant_pos.le hm hz m,?_⟩
  filter_upwards [hs] with s hs t ht j hj w hw i
  obtain ⟨L,hL,_,_,_,hL'⟩ := hs t ht j hj
  have h := hr t j (mem_Icc.mp hj).1 w hw
  exact inverse_bound ha hm hz (by have := h.large'; omega) hL
    (h.distance i) (h.upper i) (hL' w hw i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense
end
