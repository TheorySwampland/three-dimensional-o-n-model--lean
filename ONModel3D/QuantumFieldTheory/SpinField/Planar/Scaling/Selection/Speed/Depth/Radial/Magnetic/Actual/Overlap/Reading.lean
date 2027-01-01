module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Dual.Reading
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Tests outside the comparison range pay one further polynomial
power. Inside, the same gain follows from the exponential error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap

open Finset MeasureTheory Reference UniqueCFT.Report
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Meet.Reading (Hilbert)
open Meet.Taylor (table)
open Real (exp)
open Actual.Update (Layers)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : Precision} {q : Letters A} {hq : ∀ S x, 0 < entries q S x}
    {hh : Homogeneous q} {m s n a N k d : ℕ} {δ D b M : ℝ}
    {H V : Layers A}
open Actual.Update
open Actual.Update.Ring
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Meet.Reading.Orbit.Insertion (Degree)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

open Selection.Speed.Depth.Radial.Magnetic.Word.Fold
open Filter NonGaussian
local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {η ρ c C : ℝ}
variable [Nonempty A] {z : Letters A} {K : Channel (width m) A}
    {hc : Meet.Mixing.Interior K} {hz : ∀ S x, 0 < entries z S x}
open Actual.Update.Dual (Priced reading initial)
open Reverse (Test Row normAt lift mass)
variable {F : Reverse.Row A N} {B : ℝ}

def charge (m d a : ℕ) (D ρ : ℝ) := mass (a+1) ρ + 2*initial m d 0 (a+1) D

theorem charge_nonneg (m d a : ℕ) (ρ : ℝ) (hD : 0 < D) : 0 ≤ charge m d a D ρ :=
  add_nonneg (Reverse.mass_nonneg ..)
    (mul_nonneg (by norm_num) (Dual.initial_nonneg m d 0 (a+1) hD))

theorem read_near (hh : Homogeneous q) (ht : K.push q = z)
    (hk : 2 ≤ k) (hδ : 0 < δ) (hD : 0 < D)
    (hV : Decays q (input d k) δ D V) (hH : Decays q (input d k) δ D H)
    (hρ : 0 < ρ) (he : Near hc hq hz V H d k N δ D ρ)
    (hF : Update.Dual.Priced z k a 1 F) :
    Update.Dual.Priced q (input d k) (a+1+3*d) (charge m d a D ρ/(1+N))
      (reading hc hq d V F - reading hc hq d H F) := by
  have hk' : 0 < k := by omega
  intro n hn f
  let G := (reading hc hq d V F - reading hc hq d H F).comp (lift hn)
  refine Dual.unit hq ((input_two d hk').trans (input_le d k)) G (fun g hg => ?_) f
  change |F (posterior hc hq N d V (lift hn g)) - F (posterior hc hq N d H (lift hn g))| ≤ _
  rw [← map_sub]
  have hu (v : Test A N) : |F v| ≤ (1+N)^a*normAt z k v := by
    simpa only [Reverse.lift_self,one_mul] using hF N le_rfl v
  refine (hu _).trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < 1+(N:ℝ)),mul_right_comm,
    ← pow_succ]
  have hI := Dual.initial_nonneg m d 0 (a+1) hD
  by_cases hs : Update.Ring.span d*n ≤ N
  · have h := (moment_iff hz hk' _).mp (he.2 n hs hn g hg)
    refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (1+(N:ℝ))^(a+1))).trans ?_
    have hm := Reverse.mass_bound hρ (a+1) {N}
    rw [sum_singleton] at hm
    exact hm.trans ((le_add_of_nonneg_right (by positivity)).trans
      (le_mul_of_one_le_right (charge_nonneg m d a ρ hD)
        (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)))))
  have h₁ {W : Layers A} (hW : Decays q (input d k) δ D W) :
      normAt z k (posterior hc hq N d W (lift hn g)) ≤ rough m d N D :=
    (posterior_price hc hq hz hh ht hk' hδ hD hW hn g).trans
      (mul_le_of_le_one_right (rough_nonneg m d N hD) ((moment_iff hq (input_pos d hk') g).mp hg))
  have h₂ := Dual.initial_bound m (a+1) hD (by omega : N ≤ 0+Update.Ring.span d*n)
  refine (mul_le_mul_of_nonneg_left
    ((Reverse.normAt_sub z hk' _ _).trans (add_le_add (h₁ hV) (h₁ hH))) (by positivity)).trans ?_
  rw [mul_add]
  refine (add_le_add h₂ h₂).trans ?_
  rw [← add_mul,← two_mul]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Reverse.mass_nonneg ..)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap
end
