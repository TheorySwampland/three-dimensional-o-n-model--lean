module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Drawing

/-! Enlarge only the endpoint allowance, with unchanged observation and mark costs at each protection level. -/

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

theorem Estimate.enlarge (h : Estimate hν S p Q Δ k A B D H q)
    (hd : 0 ≤ D) (hh : 0 ≤ H) (hq : 0 ≤ q) (hc : D ≤ C) :
    Estimate hν S p Q Δ k A B C H q := by
  refine ⟨h.clean,fun x hx => (h.low x hx).mono Set.Subset.rfl
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd hc _) (pow_nonneg hh _)),?_⟩
  intro s x hx O ho μ Y hy h₁ ε hε
  filter_upwards [h.high x hx ho μ hy h₁ ε hε] with j hj
  exact hj.trans (add_le_add (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hd hc _) (pow_nonneg hq _)) le_rfl)

theorem drawing_pair {U : ℝ} (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Measured ν S p) (hQ : Q ∈ clusterLaws ν S p)
    (hU : UnitTwoPoint (normalizedKernel Q) Δ)
    (hA : 4096 ≤ A) (hB : A^2 < (b:ℝ)) (hU₁ : 4096 ≤ U) (hU' : U^2 < (b:ℝ)) (hH : 1 ≤ H)
    (hh : Correction hν S p Q Δ k H) (hk : Works m k hν S p Q Δ A₀ b) :
    ∃ D ≥ (1:ℝ), Estimate hν S p Q Δ k A b D H t₀ ∧
      Estimate hν S p Q Δ k U b D H t₀ := by
  obtain ⟨D,hD,he⟩ := drawing hS hp hw hQ hU hA hB hH hh hk
  obtain ⟨D',hD',he'⟩ := drawing hS hp hw hQ hU hU₁ hU' hH hh hk
  have hq : 0 ≤ t₀ := pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _
  exact ⟨max D D',hD.trans (le_max_left _ _),
    he.enlarge (zero_le_one.trans hD) (zero_le_one.trans hH) hq (le_max_left _ _),
    he'.enlarge (zero_le_one.trans hD') (zero_le_one.trans hH) hq (le_max_right _ _)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free
end
