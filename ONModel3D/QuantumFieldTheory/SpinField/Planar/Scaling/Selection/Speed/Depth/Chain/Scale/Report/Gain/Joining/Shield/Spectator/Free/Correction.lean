module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Coefficient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! In one marked cut the incoming polynomial stays present. Only the fixed inner words receive the scalar charges from the exterior coefficients. -/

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

variable [FiniteDimensional ℝ (low Q Δ P)] (e : OrthonormalBasis κ ℝ (low Q Δ P))
    (f : κ → Label a b →₀ ℝ) (g : κ → Table.Outside →₀ ℝ)
local notation "k₀" => Mobius.Table.Power.Annular.kit e f g

private theorem inverse_zoom (hr : 0 < R) (hT : T ∈ Clean U) :
    zoom Δ c R (zoom Δ (-(R⁻¹ • c)) R⁻¹ T) = T := by
  rw [zoom,zoom,Table.push_push]
  refine Table.push_id hT (fun y _ => ?_) fun y _ => ?_
  · simp only [Function.comp_apply,smul_add,smul_neg,smul_inv_smul₀ hr.ne',add_neg_cancel_left,
      id_eq]
  rw [← Real.mul_rpow (inv_pos.mpr hr).le hr.le,inv_mul_cancel₀ hr.ne',Real.one_rpow]

theorem correction (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hw : Measured ν S p)
    (hQ : Q ∈ clusterLaws ν S p) (sys : Letter.Packet.Field.Radial.System Q Δ)
    (hb : b ≤ unit/2) : ∃ H ≥ (1:ℝ), Correction hν S p Q Δ k₀ H := by
  have hi (i) : (k₀).inner i ∈ Clean (Ball 0 unit) :=
    clean_mono (inner_ball 0 unit) (clean_tab (r := unit)
      (hb.trans (half_le_self Table.unit_pos.le)) (f i))
  choose K hK hlocal using fun i => scaled (hν := hν) hS hp hw hQ sys.geometry.pair (hi i)
  obtain ⟨L,hL,hcoef⟩ := coefficient e f g hν hS hp hQ sys
  have ht : 0 ≤ ∑ i, K i := sum_nonneg fun i _ => hK i
  refine ⟨1 + L * ∑ i, K i,le_add_of_nonneg_right (mul_nonneg hL ht),?_⟩
  intro T c R M N hR hmn hT hM hN
  let W := zoom Δ (-(R⁻¹ • c)) R⁻¹ T
  have hw₁ := Table.clean_zoom (Δ := Δ) (v := -(R⁻¹ • c)) (inv_pos.mpr hR) hT
  have hw₂ := hM.zoom (v := -(R⁻¹ • c)) (inv_pos.mpr hR) hT
  rw [neg_add_cancel,inv_mul_cancel_left₀ hR.ne'] at hw₁ hw₂
  let α i := coef (normalizedKernel Q) Δ (k₀).entry (k₀).outer i W
  have ha (i) : |α i| ≤ L * N :=
    (hcoef hw₁ hw₂ i).trans (mul_le_mul_of_nonneg_left hmn hL)
  have hsum : Replaced hν S p Q (∑ i, α i • zoom Δ c R ((k₀).inner i))
      (Ball c (R*unit)) (∑ i, (L*N) * K i) :=
    Replaced.sum _ fun i _ => ((hlocal i c R hR).smul (α i)).mono Set.Subset.rfl
      (mul_le_mul_of_nonneg_right (ha i) (hK i))
  rw [mark,cut,map_sub,map_sum,inverse_zoom hR hT]
  simp only [map_smul]
  refine (hN.sub hsum).mono Set.Subset.rfl (le_of_eq ?_)
  rw [← Finset.mul_sum,add_mul,one_mul,mul_right_comm L]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free
end
