module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Tree
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Exterior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! One endpoint allowance and one low mark allowance suffice for every valid drawing of the selected annular kit. -/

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
local notation "tree₀" => tree K₀ Δ k b
set_option maxHeartbeats 1300000

theorem drawing (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Measured ν S p) (hQ : Q ∈ clusterLaws ν S p)
    (hU : UnitTwoPoint (normalizedKernel Q) Δ)
    (hA : 4096 ≤ A) (hB : A^2 < (b:ℝ)) (hH : 1 ≤ H)
    (hh : Correction hν S p Q Δ k H) (hk : Works m k hν S p Q Δ A₀ b) :
    ∃ D ≥ (1:ℝ), Estimate hν S p Q Δ k A b D H t₀ := by
  obtain ⟨C₀,h₀,he⟩ := exterior hν hS hp hQ
  obtain ⟨C,hC,hC₀,hc⟩ := merges hν hQ Δ C₀
  obtain ⟨L,hL,hL₀,hl⟩ := starts hν hS hp hw hQ hU (A₀ / t₀)
  have h₁ : 1 < A := by linarith only [hA]
  have hb : 0 < (b:ℝ) := (sq_nonneg _).trans_lt hB
  have hq : 0 < t₀ := pow_pos (inv_pos.mpr hb) _
  have hcost := (div_le_iff₀ hq).mp hL₀
  have hall {s : Shape} (x : Data s) (hx : Valid A b x) (i : Branch s) :=
    branch hA hB hx hC hc hL hl hcost hH hh hk (Fintype.card (Branch s)) i (card_le_univ _)
  refine ⟨C*L,one_le_mul_of_one_le_of_one_le hC hL,⟨?_,?_,?_⟩⟩
  · intro s x hx
    exact clean_prod _ (fun _ hi _ hj => kids_apart hA hB (subset_closure hx) hi hj)
      (fun i _ => (hall x hx i).1)
  · intro s x hx
    rw [← charge_total h₁ hB hC hx]
    refine (Replaced.prod _ (fun _ hi _ hj => kids_apart hA hB (subset_closure hx) hi hj)
      (fun i _ => (hall x hx i).2.2)).mono Set.Subset.rfl ?_
    exact le_mul_of_one_le_left (prod_nonneg fun i _ =>
      charge_positive hC hL (zero_le_one.trans hH) i) (one_le_pow₀ hC)
  intro s x hx O ho m₁ Y hY hy ε hε
  have hn := he (kids b x none) (fun i => Diagram.center x (Diagram.first i)) (extent b x) (charge A b C L t₀ x)
    (tree₀ x (Fintype.card (Branch s))) (fun i _ => extent_pos hb x i)
    (fun _ hi _ hj => margin hA hB hx hi hj) (fun i _ => (hall x hx i).1)
    (fun i _ => (hall x hx i).2.1) (fun i _ => ho i) m₁ hY hy ε hε
  rw [← charge_total h₁ hB hC hx]
  filter_upwards [hn] with j hj
  exact hj.trans (add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₀.le hC₀ _)
    (prod_nonneg fun i _ => charge_positive hC hL hq.le i)) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free
end
