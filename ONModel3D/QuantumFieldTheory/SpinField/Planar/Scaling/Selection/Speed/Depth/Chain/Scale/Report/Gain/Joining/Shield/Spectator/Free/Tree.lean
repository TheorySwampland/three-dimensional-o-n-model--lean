module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Merge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Follow the real branch program with one charge per incoming edge. The movable price loses the last contraction of a chain and the endpoint allowance absorbs precisely that loss. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Network Finset
open Equator.Rigid (normalizedKernel normalizedLaw axialUnit Measured)
open Stress (position)
open Stress.Fixed (Observable IsBoundedObservable)
open Recovery.Strong.Exterior (Cylinder)
open Network.Diagram (Shape Data Branch Leg Chain first last center size Valid endpoints marks)
open Mobius (Table Ball)
open Mobius.Table (Clean Moved Mesh Priced Kit tree kids extent)
open scoped Topology Classical

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {hν : IsFreeBoundaryState betaChi ν} {A B Δ D H q : ℝ} {s : Shape} {x : Data s}
    {κ : Type} [Fintype κ] {k : Kit κ} {O : Set (Point 2)}

variable {T W : Table} {U V : Set (Point 2)} {M N : ℝ}

open Critical.Interaction (UnitTwoPoint)
open Zoom (lens lens_limit lens_grows point_bound)
open Mobius.Table (zoom unit word clean_induction)
open Stress.Geometry (radius_smul)
open MvPolynomial (X smul_eq_C_mul)
variable {v c : Point 2} {R r : ℝ}

open Mobius.Table (coef clean_mono clean_tab inner_ball inner_mono cut mark run)
open Mobius.Table.Power (Works)
open Eliminate (low Label)
variable {a b P A₀ : ℝ} {m n : ℕ} {sys : Letter.Packet.Field.Radial.System Q Δ}


open Diagram.Forest (subtree children roots length)
open Mobius.Table (kids_eq kids_inside kids_apart extent_pos extent_le)
variable {C L : ℝ} {b : ℕ} {j : Branch s}

local notation "K₀" => normalizedKernel Q
local notation "t₀" => ((b:ℝ)⁻¹)^m
local notation "rate" => charge A b C L
local notation "tree₀" => tree K₀ Δ k b
set_option maxHeartbeats 1300000

theorem branch (hA : 4096 ≤ A) (hB : A^2 < (b:ℝ)) (hx : Valid A b x)
    (hC : 1 ≤ C) (hc : Merges hν S p Q Δ C)
    (hL : 1 ≤ L) (hl : Starts hν S p Q Δ L) (hcost : A₀ ≤ L*t₀)
    (hH : 1 ≤ H) (hh : Correction hν S p Q Δ k H)
    (hk : Works m k hν S p Q Δ A₀ b) (n : ℕ) (i : Branch s)
    (hdepth : (subtree A b x univ i).card ≤ n) :
    Joint hν S p Q Δ (tree₀ x n i) (Diagram.center x (Diagram.first i)) (extent b x i)
      (rate t₀ x i) (rate H x i) := by
  have h₁ : 1 < A := by linarith only [hA]
  have hp : (1:ℝ) < b := by nlinarith only [hA,hB]
  have hb := zero_lt_one.trans hp
  have hq : 0 ≤ t₀ := pow_nonneg (inv_nonneg.mpr hb.le) _
  have hq' : t₀ ≤ H :=
    (pow_le_one₀ (inv_nonneg.mpr hb.le) (inv_le_one_of_one_le₀ hp.le)).trans hH
  induction n generalizing i with
  | zero =>
    have hi : i ∈ subtree A b x univ i :=
      Diagram.Forest.mem_subtree.mpr ⟨mem_univ i,Or.inl rfl⟩
    exact ((card_pos.mpr ⟨i,hi⟩).not_ge hdepth).elim
  | succ n ih =>
    rw [charge_eq h₁ hB hC hx,charge_eq h₁ hB hC hx]
    cases i with
    | inl i =>
      have he : kids b x (some (.inl i)) = ∅ := by
        rw [kids_eq h₁ hB hx,Diagram.Forest.no_child_leg h₁ hB]
      simp only [he,length,card_empty,prod_empty,pow_zero,mul_one]
      exact hl (x.1 i).2.2 (x.1 i).1 _ (x.1 i).2.1.property
    | inr i =>
      let J := kids b x (some (.inr i))
      let R := (x.2 i).2.val
      have hR : 0 < R := (x.2 i).2.property
      have hchild (j) (hj : j ∈ J) := ih j (by
        unfold J at hj
        rw [kids_eq h₁ hB hx] at hj
        have ht := Diagram.Forest.child_subtree_card_lt h₁ hB hj
        omega)
      let r := extent b x
      let v := fun j => Diagram.center x (Diagram.first j)
      have hg := hc J v r (rate t₀ x) (rate H x) (tree₀ x n)
        (c := (x.2 i).1) (R := R*unit) (mul_pos hR Table.unit_pos)
        (fun j _ => extent_pos hb x j)
        (fun j _ => charge_positive hC hL (zero_le_one.trans hH) j)
        (fun _ hi _ hj => kids_apart hA hB (subset_closure hx) hi hj)
        (fun _ hj => kids_inside hA hB (subset_closure hx) hj)
        (fun _ hi _ hj => margin hA hB hx hi hj)
        (fun _ hj => (chamber hA hB hx hj).1) (fun _ hj => (chamber hA hB hx hj).2) hchild
      have hv (j) : 0 ≤ rate t₀ x j := charge_positive hC hL hq _
      let P (a : ℝ) := C^J.card * (∏ j ∈ J, rate a x j)
      have h₀ : 0 ≤ P t₀ := mul_nonneg (pow_nonneg (zero_le_one.trans hC) _)
        (prod_nonneg fun j _ => hv j)
      have hm : P t₀ ≤ P H := mul_le_mul_of_nonneg_left
        (prod_le_prod₀ (fun j _ => hv j) (fun j _ => charge_mono hC hL hq hq' j))
        (pow_nonneg (zero_le_one.trans hC) _)
      have hy := chain hk hh hH (by exact_mod_cast hp.le) hR h₀ hm hg.1 hg.2.1 hg.2.2 (s.2.2 i)
      have hz : Joint hν S p Q Δ (tree₀ x (n+1) (.inr i))
          (Diagram.center x (Diagram.first (.inr i))) (extent b x (.inr i))
          (A₀*(t₀^(s.2.2 i)*P t₀)) (H^(s.2.2 i+1)*P H) := hy
      refine hz.mono ?_ ?_
      · change _ ≤ L*t₀^(s.2.2 i+1)*P t₀
        rw [← mul_assoc A₀,pow_succ',← mul_assoc L]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcost (pow_nonneg hq _)) h₀
      change _ ≤ L*H^(s.2.2 i+1)*P H
      rw [mul_assoc]
      exact le_mul_of_one_le_left (mul_nonneg
        (pow_nonneg (zero_le_one.trans hH) _) (h₀.trans hm)) hL

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free
end
