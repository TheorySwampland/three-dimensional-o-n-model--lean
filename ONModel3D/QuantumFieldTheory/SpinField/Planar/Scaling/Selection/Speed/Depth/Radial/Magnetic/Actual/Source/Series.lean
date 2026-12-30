module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Source.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Transport.Truncate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Layer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Operator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The response to an entire layer series. Only finitely many radii
can enter the low coefficients on a given window. The remaining tail
may be taken arbitrarily far out and transported with zero removal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Source

open Finset MeasureTheory Reference
open Critical Stress.Fixed Meet
open NonGaussian (betaChi)
open Meet.Reading (Hilbert)
open Real (exp)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Spin
open Chain.Scale.Report.Gain.Carrier.Feedback
open Recovery.Layer.Band (Tree.Visits)
open Recovery.Layer.Band.Tree (one combine extent power width_extent width_combine)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open UniqueCFT.Report (Law)
open Thermal.Exclusion.Wall.Prediction (Pin)
open scoped Classical ENNReal

local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

theorem split {p : Letters A} {k : ℕ} {d τ : ℝ} {z : ∀ r, Word A r → ℝ}
    (hk : 1 ≤ k) (hd : 0 < d) (hz : Decays p (2*k) (2*d) τ z) (R : ℕ) :
    ∃ X, Bound p k d (exp (-(d*R))*τ) X ∧
      summed p z = ∑ r ∈ range R, (Hilbert.tests p).expand (box r) (z r)+X := by
  let g (r : ℕ) : Word A r → ℝ := if r < R then 0 else z r
  have hle (r : ℕ) : exp (d*(r:ℝ))*layer_size p (2*k) g r ≤
      exp (-(d*R))*(exp (2*d*r)*layer_size p (2*k) z r) := by
    by_cases hr : r < R
    · have h₁ : layer_size p (2*k) g r = 0 := by
        unfold layer_size g
        rw [ite_eq_left hr,← Meet.Correction.expand_apply,map_zero,← toReal_eLpNorm,
          eLpNorm_congr_ae (Lp.coeFn_zero _ _ _),eLpNorm_zero,ENNReal.toReal_zero]
      rw [h₁,mul_zero]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le lpNorm_nonneg)
    · have h₁ : layer_size p (2*k) g r = layer_size p (2*k) z r := by
        unfold layer_size g
        rw [ite_eq_right hr]
      rw [h₁,← mul_assoc,← Real.exp_add]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) lpNorm_nonneg
      have h₂ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (not_lt.mp hr) : (R:ℝ) ≤ r) hd.le
      linarith only [h₂]
  have hs := hz.summable.mul_left (exp (-(d*R)))
  have hs' : Summable fun r : ℕ => exp (d*(r:ℝ))*layer_size p (2*k) g r :=
    hs.of_nonneg_of_le (fun _ => mul_nonneg (Real.exp_pos _).le lpNorm_nonneg) hle
  have hg : Decays p (2*k) d (exp (-(d*R))*τ) g := by
    refine ⟨hs',(hs'.tsum_le_tsum hle hs).trans ?_⟩
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hz.bound (Real.exp_pos _).le
  refine ⟨summed p g,⟨g,hg,rfl⟩,?_⟩
  let f (r : ℕ) : Hilbert p := if r < R then (Hilbert.tests p).expand (box r) (z r) else 0
  have hf : HasSum f (∑ r ∈ range R, (Hilbert.tests p).expand (box r) (z r)) := by
    have h₁ : HasSum f (∑ r ∈ range R, f r) := hasSum_sum_of_ne_finset_zero fun r hr =>
      ite_eq_right (mt mem_range.mpr hr)
    rwa [sum_congr rfl fun r hr => (ite_eq_left (mem_range.mp hr) : f r = _)] at h₁
  have ht := hf.add (Transport.summed_hasSum hd hk hg)
  refine (Transport.summed_hasSum (by positivity) hk hz).unique (ht.congr_fun fun r => ?_)
  by_cases hr : r < R
  · simp only [f,g,ite_eq_left hr,← Meet.Correction.expand_apply,map_zero,add_zero]
  · simp only [f,g,ite_eq_right hr,zero_add]

/-- The first possible spin entry of a radius. -/
def delay (m r : ℕ) : ℕ := if hm : 1 ≤ m then (reach_core hm r).choose else 0

theorem delay_spec {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    r ≤ core m (delay m r) ∧ (width m:ℝ)^delay m r ≤ 2*(width m:ℝ)*(1+r) := by
  rw [delay,dite_eq_left hm]
  exact (reach_core hm r).choose_spec

def radius (m n : ℕ) : ℕ := ∑ i ∈ range (n+1), (core m i+1)

variable {B : Type} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] [Nonempty B]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : ProbabilityMeasure Ω}
    {m s n : ℕ} {K : Channel (width m) B} {c : Law B}
    {β : Group3 →* Equiv.Perm B} {ℓ : ℕ → ℕ} {P : ∀ i, Recovery.Letter.Sensor B 0 (ℓ i)}
    {q : ℕ → Letters B} {κ δ C η : ℝ} {U : ℕ → E → Ω → ℝ} {π : ℕ → (Ω → ℝ) → E}
    {𝒱 : ℕ → Set (Ω → B → ℝ)} (h : Stage ν m s n K c β ℓ P q κ δ C η U π 𝒱)

def piece (m : ℕ) (P : ∀ i, Recovery.Letter.Sensor B 0 (ℓ i)) (U : ℕ → E → Ω → ℝ)
    (π : ℕ → (Ω → ℝ) → E) (a : ℕ) (z : ∀ r, Word B r → ℝ) (r : ℕ) : ℕ → E :=
  start m P U π a (delay m r) (fun w => z r ((box r).restrict w))

/-- Sum of all the coefficients that can have entered by the last step. -/
def removed (m n : ℕ) (P : ∀ i, Recovery.Letter.Sensor B 0 (ℓ i)) (U : ℕ → E → Ω → ℝ)
    (π : ℕ → (Ω → ℝ) → E) (a : ℕ) (z : ∀ r, Word B r → ℝ) (j : ℕ) : E :=
  ∑ r ∈ range (radius m n), piece m P U π a z r j

omit [Nonempty B] [MeasurableSingletonClass B] [NormedSpace ℝ E] in
theorem removed_eq {a R j : ℕ} {z : ∀ r, Word B r → ℝ} (hm : 1 ≤ m)
    (hR : radius m n ≤ R) (hj : j ≤ n+1) :
    removed m n P U π a z j = ∑ r ∈ range R, piece m P U π a z r j := by
  refine sum_subset (range_mono hR) fun r _ hr => ?_
  have hh : radius m n ≤ r := not_lt.mp (mt mem_range.mpr hr)
  have he : n < delay m r := by
    by_contra! he'
    have h₁ := single_le_sum (f := fun i => core m i+1) (fun i _ => Nat.zero_le _)
      (mem_range.mpr (show delay m r < n+1 by omega))
    change core m (delay m r)+1 ≤ radius m n at h₁
    have h₂ := (delay_spec hm r).1
    omega
  exact start_zero (by omega)

theorem run_split {a R j : ℕ} {z : ∀ r, Word B r → ℝ}
    {Λ : ∀ i, E →ₗ[ℝ] Hilbert (q i)} (hR : radius m n ≤ R) (haj : a ≤ j) (hj : j ≤ n+1)
    {X : Hilbert (q a)}
    (he : summed (q a) z = ∑ r ∈ range R, (Hilbert.tests (q a)).expand (box r) (z r)+X) :
    h.run Λ a (summed (q a) z) (removed m n P U π a z) j =
      (∑ r ∈ range R, h.run Λ a ((Hilbert.tests (q a)).expand (box r) (z r))
        (piece m P U π a z r) j)+h.run Λ a X 0 j := by
  let b := piece m P U π a z
  let Y (r : ℕ) := (Hilbert.tests (q a)).expand (box r) (z r)
  rw [← h.run_sum (range R) Y b haj]
  induction j, haj using Nat.le_induction with
  | base => rw [h.run_start,h.run_start,h.run_start,he]
  | succ j haj ih =>
    rw [h.run_step haj,h.run_step haj,h.run_step haj,ih (by omega),Pi.zero_apply,map_zero,
      sub_zero,removed_eq (h.one_le.trans h.le) hR (by omega)]
    rw [add_sub_right_comm,map_add]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Source
end
