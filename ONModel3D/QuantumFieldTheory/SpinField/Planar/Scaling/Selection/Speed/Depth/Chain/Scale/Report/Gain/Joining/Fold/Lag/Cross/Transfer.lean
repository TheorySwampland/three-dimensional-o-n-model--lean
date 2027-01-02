module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Cross.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Late
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two measured covariances differ only by the local block and neighboring-chart errors. The derivative of the second coordinate is computed by composing the same two maps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Cross

open Critical Filter Finset Reference PowerSeries WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (positive)
open Meet.Resolvent (Sequence)
open Actual Potential
open Actual.Ancestor
open Actual.Ancestor.Insert (pair before after)
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Selection.Letter.Packet.Field (Model)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Recovery.Letter (Word)
open Real (exp)
open scoped Classical Topology

variable {A X I : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [Fintype I] [FiniteDimensional ℝ X] {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g l : Filter ℕ} {w J : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ : ℝ} {hκ : 0 < κ} {r : Route A (Word A m)} {f : ℕ → Update.Layers A}
    {S : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {p : Potential.Profile v g w Z D hκ r f S χ} {B : OrthonormalBasis I ℝ X}
    (d : Directions p B)
    {R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × Test.Dual A))}
    {U : ℤ → Reference.Expansion ℕ A X} {s j n k t : ℕ} {x y : X}

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

local notation "H" => measured_rows (Jet.row p.R p.F)
local notation "Q₀" => fun t => Test.sample (Z t) (positive (p.hz t) hκ)
local notation "U₀" => fun t => Panel.localWords (Meet.Reading.Sample.law ((Q₀) t)) (H t)
local notation "θ" => fun (s j : ℕ) => Actual.Window.direction R (fun _ => -(j:ℤ)) s
local notation "t₀" => fun (s j : ℕ) => move (-(j:ℤ)) s

def Compared {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
    (U : ℤ → Reference.Expansion ℕ A X)
    (W : ∀ (_ : ℕ) (j : ℕ), X → X → Word A (j^2) → Direction)
    (k b s j : ℕ) (e : ℝ) : Prop :=
  ∀ n ≤ ⌈exp ((b:ℝ)*j)⌉₊, ∀ (hu : j^2 ≤ n) (hv : (j-1)^2 ≤ n)
    (a : Reverse.Test A n), (∀ z, |a z| ≤ 1) →
  ∀ x, ‖x‖ ≤ 1 → ∀ y, ‖y‖ ≤ 1 →
    testNorm k 1 ((∑ c, source hc U s j x (W s j x y) hu a c) -
      target U s (j-1) x (W s (j-1) x y) hv a) ≤ e

theorem transferred (hR : ∀ s, R s 0 = 0)
    (ht : (t₀) s j = t) (ht' : (t₀) s (j-1) = t+1)
    (ha : Panel.Same ((θ) s j) U ((U₀) t) s j)
    (ha' : Panel.Same ((θ) s (j-1)) U ((U₀) (t+1)) s (j-1))
    (hv : Visible p k t) (hv' : Visible p k (t+1))
    (he : ((H t).forward (D.pull v.K)).comp ((θ) s j) = (θ) s (j-1))
    (hprice : ∀ o ≤ k, Panel.pullPrice B.toBasis ((θ) s j) o ≤ exp j)
    {b : ℕ} {e : ℝ} (he₀ : 0 ≤ e)
    (hu : ∀ n ≤ ⌈exp ((b:ℝ)*j)⌉₊, Updated d k j t e n) :
    Compared v.interior U (fun s j => Lag.charge d R s j) k b s j (((k:ℝ)+1) * (exp j * e)) := by
  intro n hr h₁ h₂ a hA x hx y hy
  obtain ⟨hn,hn',hh⟩ := hu n hr
  let u := leading d t hn h₁ a
  let v' := following d (t+1) hn' h₂ a
  let Q := (H t).forward (D.pull v.K)
  have hcost (o : ℕ) (ho : o ≤ k) :
      |coeff o (pull B.toBasis ((θ) s j) u x y) -
        coeff o (pull B.toBasis ((θ) s (j-1)) v' x y)| ≤ exp j * e := by
    rw [← he,← pull_chain B.toBasis (Actual.Window.direction_zero hR _ _)]
    refine (Panel.pull_difference B.toBasis _ (f := u)
      (g := fun i z => pull B.toBasis Q v' z (B i)) he₀ ?_ hx hy).trans
      (mul_le_mul_of_nonneg_right (hprice _ ho) he₀)
    intro i r hro z hz
    rw [← map_sub]
    refine le_trans ?_ (hh h₁ h₂ a hA i z hz)
    simpa only [realNorm_eq,abs_one,one_pow,mul_one] using
      coeff_le_radius realNorm k 1 (hro.trans ho) (u i z - pull B.toBasis Q v' z (B i))
  simp only [testNorm,radius_eq,realNorm_eq,abs_one,one_pow,mul_one]
  refine (sum_le_card_nsmul _ _ (exp j * e) ?_).trans_eq ?_
  · intro o ho
    have h₀ := mem_range_succ_iff.mp ho
    have hh' := displayed d hR ht' ha' hv' hn' a (extract h₂) hx hy h₀
    rw [map_sub,source_coeff d hR ht ha hv hn h₁ a hx hy h₀]
    unfold target Posterior.crop
    rw [hh']
    exact hcost o h₀
  rw [card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

theorem expense {P : ℕ} (hj : 4 ≤ j) (hk : k ≤ j) :
    ((k:ℝ)+1) * (exp j * (2 * exp (2-(j:ℝ)) ^ (2*(P+3)))) ≤ exp (-(P:ℝ)*j) := by
  have hk' : (k:ℝ)+1 ≤ exp j :=
    (add_le_add (Nat.cast_le.mpr hk) le_rfl).trans (Real.add_one_le_exp _)
  have h₂ : (2:ℝ) ≤ exp j := by
    have h : (1:ℝ) ≤ j := Nat.one_le_cast.mpr (by omega)
    exact (by linarith only [h] : (2:ℝ) ≤ (j:ℝ)+1).trans (Real.add_one_le_exp _)
  rw [← mul_assoc,← mul_assoc]
  refine le_trans ?_ (cell_error hj 3 P)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hk' (Real.exp_pos _).le) h₂
    (by norm_num) (by positivity)).trans_eq ?_
  rw [← Real.exp_add,← Real.exp_add]
  congr 1
  push_cast
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Cross
end
