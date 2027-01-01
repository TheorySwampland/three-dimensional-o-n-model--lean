module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Comparison.Split
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! In the empty central region the scalar is itself a genuine insertion at
the smaller aperture. Use the connected estimate before taking absolute values. -/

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

theorem blank_insert (hu : 0 < u) (hq : 4*u ≤ q) (F : Frame) (f ω : Point 2 → ℝ) :
    F.insert u 0 (F.blank q 0 f) ω = F.A := by
  have hp : 0 < q := by linarith only [hu,hq]
  rw [center_insert,mask_vacant hu (fun _ hx => blank_zero hp (hx.trans hq) F f),
    magneticWeight,blank_zero hp (by rw [norm_zero]; exact hp.le),mul_zero,zero_smul,sub_zero]

theorem scalar_partial (hρ : 0 < F.ρ) (hf : CompactSource f) (hu : 0 < u)
    (hq : 4*u ≤ q) (ω : Point 2 → ℝ) (z : Site) :
    let G := F.blank q 0 f
    partialRead F q u f ω F.A z =
      (F.mass G/F.mass f) * (F.pair u u z G ω + F.one u 0 G ω * F.one u z G ω) := by
  intro G
  rw [partialRead,mask_mean hρ hf,Frame.pair,sub_add_cancel]
  unfold G
  rw [blank_insert hu hq,read,mul_comm F.A]

theorem scalar_sum (hρ : 0 < F.ρ) (hf : CompactSource f) (hu : 0 < u)
    (hq : 4*u ≤ q) (ω : Point 2 → ℝ) (W : Site → ℝ) (R : ℝ) (i : Fin 3) :
    let G := F.blank q 0 f
    quadrature F R i W (partialRead F q u f ω F.A) =
      (F.mass G/F.mass f) * (quadrature F R i W (productRead F u u G ω) +
        F.one u 0 G ω * quadrature F R i W (oneRead F u G ω)) := by
  intro G
  simp only [quadrature,Finset.mul_sum,← Finset.sum_add_distrib,mul_add,
    productRead,oneRead]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [scalar_partial hρ hf hu hq]
  unfold G
  ring

theorem scalar_sum_bound (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hf : PositiveSource f B) (hu : 0 < u) (hq : 4*u ≤ q)
    (hP : |quadrature F R i W₁ (productRead F u u (F.blank q 0 f) ω)| ≤ C)
    (hN : |F.one u 0 (F.blank q 0 f) ω| ≤ N)
    (hS : |quadrature F R i W₁ (oneRead F u (F.blank q 0 f) ω)| ≤ J) :
    |quadrature F R i W₁ (partialRead F q u f ω F.A)| ≤ C + N*J := by
  have hg := hf.blank F q 0
  have hp : 0 < F.mass f := Rigid.Special.Source.Insertion.mass_pos
    (Frame.covered_weight hρ hf.toCompactSource)
  have hq' : 0 < F.mass (F.blank q 0 f) := Rigid.Special.Source.Insertion.mass_pos
    (Frame.covered_weight hρ hg.toCompactSource)
  have hd := Frame.mass_mono hν hρ hg.toCompactSource hf.toCompactSource hg.nonneg
    (Frame.blank_le hf.nonneg F q 0)
  rw [scalar_sum hρ hf.toCompactSource hu hq,abs_mul,abs_of_pos (div_pos hq' hp)]
  refine (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hp).mpr hd)).trans ?_
  exact (abs_add_le ..).trans (add_le_add hP (by
    rw [abs_mul]
    exact mul_le_mul hN hS (abs_nonneg _) ((abs_nonneg _).trans hN)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
