module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Comparison.Terms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Separate the central annulus and the region where the larger hole is
already disjoint from the second insertion. The three gate decompositions
are identities at every lattice site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics Real Set
open Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Insertion (Frame PositiveSource CompactSource cut cut_mem cut_one cut_zero)
open Rigid.Special.Source.Insertion (bulk cov)
open scoped Topology

variable {F : Frame} {a : Velocity} {x y o : Point 2} {i : Fin 3}
    {f ω : Point 2 → ℝ} {B L D u v r M K H : ℝ}

open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.LatticeMaximalCorrelation (shift_sub)
open Selection.Observation.Estimate.Discrete (Raw)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Rigid.Special.Source.Insertion (point_bounded)

variable {ν : State} {g : Gauge F.ν B} {c : Costs F.ν}
    {U : Raw} {z : Site} {d b e A : ℝ} {X Y : Observable}

open Rigid.Special.Source.Insertion (mean_smul mean_sub mean_add Density)
open Rigid.Special.Source.Lattice (siteAt site_measurable cell_change)
variable {Z : Observable} {ι : Type} {S T : Point 2 → Observable}

open Selection.Speed (spacing)
open Construction.Displacement (step)
open QFTInfra.LatticeMaximalCorrelation renaming shift → translateMark

variable {I : Finset Site} {j : Fin 3} {w : Site} {χ : Site → ℝ}

open Insertion (cut_scale cut_smooth cut_compact Edge)
variable {p q v₀ : Point 2} {C J : ℝ}

open Insertion (Pricing Rate expense)
open Equator.Quiet.Profile.Price (Exponential Hole)
variable {P : Pricing F.ν B} {q₀ : Hole} {G : Point 2 → ℝ}

open Rigid.Special.Source.Flux (Stage)
open QFTInfra.LatticeMaximalCorrelation (shift_zero)
variable {κ : Primitive.Control} {W : ℝ → FieldLaw 2} {O : Set (FieldLaw 2)}
    {T N R q p L₀ C₀ J₀ Z₀ A₀ D₀ H₀ : ℝ} {m n k : ℕ}

variable {E : Engine F B} {y₀ : ℝ}
    {W₁ W₂ V₁ V₂ : Site → ℝ}

theorem band_eq (F : Frame) (hb : 0 < b) (hr : 4*b ≤ R) :
    bandGate F R b = outer F R - outer F b := by
  funext z
  have hR : 0 < R := by linarith only [hb,hr]
  rw [bandGate,Pi.sub_apply,outer,outer]
  rcases le_total (4*b) ‖F.position z‖ with hz|hz
  · rw [cut_zero hb hz,sub_zero,sub_zero,mul_one]
  rw [cut_one hR (hz.trans hr),one_mul]

theorem near_plus_far (F : Frame) (hb : 0 < b) (hr : 4*b ≤ r) (hR : 4*r ≤ R) :
    outer F R - outer F b = bandGate F r b + bandGate F R r := by
  rw [band_eq F hb hr,band_eq F (by linarith only [hb,hr] : 0 < r) hR]
  abel

theorem band_support (hb : 0 < b) (hr : 0 < R) (hz : bandGate F R b z ≠ 0) :
    b < ‖F.position z‖ ∧ ‖F.position z‖ < 4*R := by
  constructor
  · exact lt_of_not_ge fun hh => hz (by
      rw [bandGate,outer,outer,cut_one hb hh,sub_self,mul_zero])
  exact lt_of_not_ge fun hh => hz (by rw [bandGate,outer,cut_zero hr hh,zero_mul])

theorem band_bound (F : Frame) (b R : ℝ) (z : Site) : |bandGate F R b z| ≤ 1 := by
  rw [bandGate,outer,outer,abs_mul,abs_of_nonneg (cut_mem _ _).1,
    abs_of_nonneg (sub_nonneg.mpr (cut_mem _ _).2)]
  exact (mul_le_of_le_one_right (cut_mem _ _).1 (sub_le_self _ (cut_mem _ _).1)).trans
    (cut_mem _ _).2

theorem blank_disjoint (hq : 0 < q) (hu : 0 < u)
    (hz : 4*q+4*u ≤ ‖F.position z‖) (f ω : Point 2 → ℝ) :
    F.insert u z (F.blank q 0 f) ω = F.insert u z f ω := by
  have he : F.removed u z (F.blank q 0 f) = F.removed u z f := by
    funext x
    rw [Frame.removed,Frame.removed,blank_factor]
    rcases le_total (4*q) ‖x‖ with hx|hx
    · rw [cut_zero hq hx,sub_zero,mul_one]
    have hm : 4*u ≤ ‖x-F.position z‖ := by
      linarith only [norm_le_norm_add_norm_sub x (F.position z),hx,hz]
    rw [cut_zero hu hm,mul_zero,mul_zero]
  rw [Frame.insert,Frame.insert,he,blank_factor,cut_zero hq (by linarith only [hz,hu]),
    sub_zero,mul_one]

theorem partial_far (hq : 0 < q) (hu : 0 < u)
    (hz : 4*q+4*u ≤ ‖F.position z‖) (f ω : Point 2 → ℝ) (X : Observable) :
    partialRead F q u f ω X z = read F f (F.mask q 0 f X) (F.insert u z f ω) := by
  rw [partialRead,blank_disjoint hq hu hz]

theorem product_far (hρ : 0 < F.ρ) (hf : CompactSource f)
    (ha : IsBoundedObservable F.A) (ω : Point 2 → ℝ) (q u : ℝ) (z : Site) :
    productRead F q u f ω z =
      read F f (F.mask q 0 f F.A) (F.insert u z f ω) -
        magneticWeight F q f ω * sliceRead F u f ω (F.point 0) z -
        F.one q 0 f ω * oneRead F u f ω z := by
  have hw := Frame.covered_weight hρ hf
  have hh := Frame.insert_bounded hρ ha hf u z ω
  have hm := mask_bounded hρ hf q ha
  have hp := point_bounded (F := F) hρ 0
  rw [productRead,Frame.pair,center_insert,sub_mul,
    mean_sub (X := F.mask q 0 f F.A * F.insert u z f ω)
      (Y := (magneticWeight F q f ω • F.point 0) * F.insert u z f ω)
      hw (hm.mul hh) ((hp.smul _).mul hh),smul_mul_assoc,mean_smul,sliceRead,read,read,
      mul_comm (F.mask q 0 f F.A),mul_comm (F.point 0)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
