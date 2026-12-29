module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Column.Basis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Invariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Flip.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Endpoint.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Separation
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Column.Swap
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Column.Vanishing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Column.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Neutral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Ground.Trace

/-! Read the neutral column with the normalized spin law of this row.
Exchange of the two labels cancels the relative orientation in the
annular derivative, so both entries use the same scalar coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Column

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial hiding step shrink twist
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

open Uniqueness.Rank.Radial Angular
open Angular.Column (separation ends zone inner_radius twist fixed_color)
open Thermal.Dose.Leg.Insert (neutral)
open Thermal.Dose.Neutral.Fourier (charge)

variable {K : Kernel 2} {Δ s : ℝ} {Q : FieldLaw 2} {μ : Thermal.Crossing.Spectrum}
    (r : Thermal.Bond.Radial Q Δ μ) (horth : OrthogonalLaw (Q.map (fun ω => r.unit.val • ω)))

include horth in
private theorem pair_swap
    (g : Geometry r.K Δ) {x : Dose.Leg.Magnetic r.K Δ} (hx : x ∈ neutral r.K Δ)
    {p : Location} (h : Place s (two p)) (a : Sheet) (ha : charge a.q = 0) :
    ⟪x,pairBasis r.K Δ h a 1⟫_ℝ = ⟪x,pairBasis r.K Δ h a 0⟫_ℝ := by
  let V := pairBasis r.K Δ h a
  have hs : neutral r.K Δ ≤ (ℝ ∙ (V 1 - V 0))ᗮ := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (Submodule.isClosed_orthogonal _)
    rintro _ ⟨b,rfl⟩
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    rw [inner_sub_right,sub_eq_zero]
    let e := Equiv.swap (1 : Fin 2) 0
    let E : Equiv.Perm (Spin.Color a.n) := Equiv.arrowCongr (Equiv.refl _) e
    simp only [V,pairBasis,inner_sum]
    conv_rhs => rw [← Equiv.sum_comp E]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hc : (product a.q l).re = (product a.q (E l)).re :=
      Thermal.Dose.Leg.Insert.exchange (invariant ha) l e
    have hb := Wedge.Kernel.swap_read r horth g (Equiv.swap 1 0) b (pairWord h a 1 l)
    rw [Angular.swap_word] at hb
    rw [real_inner_smul_right,real_inner_smul_right,hc,basis,basis,
      real_inner_smul_right,real_inner_smul_right,hb]
    rfl
  exact sub_eq_zero.mp ((inner_sub_right ..).symm.trans
    (Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hs hx)))

open Thermal.Dose.Leg (half pair pair_lt half_twice flip normalized)
open Thermal.Dose.Leg.Insert (site site_radius action action_basis buffer neutral)
open Thermal.Infrared.Replica.Endpoint (field middle column)
open NonGaussian.Pairing (WordBound)

variable {i : Fin 3} {k : ℕ} {b : Bool}

open Thermal.Dose.Neutral.Dipole (vacuum)
open Thermal.Infrared.Wedge.Ground (vacuum_mem)
variable (p : Angular.Profile r.K Δ) (hw : WordBound Q) {x y : Dose.Leg.Magnetic r.K Δ}

include horth hw

theorem entry (hx : x ∈ neutral r.K Δ) (hy : y ∈ neutral r.K Δ)
    (i : Fin 3) (b : Bool) (hk : 0 < buffer k ∧ buffer k < 1/4) :
    ⟪x,p.point (separation k) (ends i k b) y⟫_ℝ =
      (2 * (buffer k)^Δ) * ⟪x,column r.K Δ i k b (twist r.K Δ i b y)⟫_ℝ := by
  have h := boundary_place (zone hk).1 (zone hk).2 (Angular.Column.outer i k b) (inner_radius i b hk.1)
  have ht : UnitRadius (buffer k) := ⟨hk.1,hk.2.le.trans (by norm_num)⟩
  rw [neutral_eq] at hy
  let L := (innerSL ℝ x).comp (p.point (separation k) (ends i k b))
  let B := (innerSL ℝ x).comp ((column r.K Δ i k b).comp (twist r.K Δ i b))
  refine ContinuousLinearMap.eqOn_closure_span (f := L) (g := (2 * (buffer k)^Δ) • B)
    (s := balanced r.K Δ) ?_ hy
  rintro _ ⟨a,ha,rfl⟩
  change ⟪x,p.point (separation k) (ends i k b) (a.value r.K Δ)⟫_ℝ =
    (2 * (buffer k)^Δ) * ⟪x,column r.K Δ i k b
      (twist r.K Δ i b (a.value r.K Δ))⟫_ℝ
  rw [p.colors h,inner_add_right,pair_swap r horth p.geometry hx h a ha,
    fixed_color r p.geometry hw ht h,real_inner_smul_right]
  ring

open Thermal.Infrared
open Thermal.Infrared.Wedge (matrix legs)
open Thermal.Infrared.Replica
open Thermal.Dose.Leg.Insert (buffer_small)
open Double (determinant)

variable {d e : ℝ} (hu : Δ ≤ 3/4)

theorem compare (hx : x ∈ neutral r.K Δ) (hy : y ∈ neutral r.K Δ)
    (ht : Thermal.Dose.Leg.flip r.K Δ i y = y) (b : Bool)
    (hk : 0 < buffer k ∧ buffer k < 1/4) :
    determinant (vacuum r.K Δ) x y (p.point (separation k) (ends i k b)) =
      (2 * (buffer k)^Δ)^2 * determinant (vacuum r.K Δ) x y (column r.K Δ i k b) := by
  have hv := vacuum_mem r.K Δ
  have ha {z w : Dose.Leg.Magnetic r.K Δ} (hz : z ∈ neutral r.K Δ) (hw' : w ∈ neutral r.K Δ) :=
    entry r horth p hw hz hw' i b hk
  rw [determinant,determinant,ha hx hy,ha hv hv,ha hx hv,
    ha hv hy,Angular.Column.twist_fixed ht,Angular.Column.twist_fixed (flip_vacuum p.geometry i)]
  ring

theorem vanish (hx : x ∈ neutral r.K Δ) (hy : y ∈ neutral r.K Δ)
    (hc : ⟪x,vacuum r.K Δ⟫_ℝ = 0) (he : Eigen (magneticExtension r.K) Δ e y)
    (ho : ⟪x,y⟫_ℝ = 0) (ht : Thermal.Dose.Leg.flip r.K Δ i y = y)
    (hp : ∀ s, 0 < s → s < 1/4 → p.Positive hu s x y) (d : ℝ) :
    ∀ᶠ k in atTop, ∀ b, Thermal.Dose.Neutral.wedge (matrix i (legs i d e x y) k b)
      false true = 0 := by
  filter_upwards [buffer_small] with k hk b
  obtain ⟨hs,hb⟩ := zone hk
  have hz : ⟪x,flow (magneticExtension r.K) Δ (separation k) y⟫_ℝ = 0 := by
    rw [he _ ⟨hs,hb.le.trans (by norm_num)⟩,real_inner_smul_right,ho,mul_zero]
  have hd := p.detect_boundary hu hs hb hc hz (hp _ hs hb)
    (Angular.Column.outer i k b) (inner_radius i b hk.1)
  rw [compare r horth p hw hx hy ht b hk] at hd
  have hpos : 0 < 2 * buffer k ^ Δ := mul_pos zero_lt_two (Real.rpow_pos_of_pos hk.1 _)
  have hzero := (mul_eq_zero.mp hd).resolve_left (pow_pos hpos 2).ne'
  rw [← Endpoint.value r p.geometry hw,Endpoint.tangent,real_inner_smul_right,
    Endpoint.reading,← determinant,hzero,mul_zero]

theorem inserts (hx : x ∈ neutral r.K Δ) (hy : y ∈ neutral r.K Δ)
    (hc : ⟪x,vacuum r.K Δ⟫_ℝ = 0) (he : Eigen (magneticExtension r.K) Δ e y)
    (ho : ⟪x,y⟫_ℝ = 0) (ht : Thermal.Dose.Leg.flip r.K Δ i y = y)
    (hp : ∀ s, 0 < s → s < 1/4 → p.Positive hu s x y) (d : ℝ) :
    Wedge.Inserts d e x y := by
  refine ⟨i,?_⟩
  filter_upwards [vanish r horth p hw hu hx hy hc he ho ht hp d] with k hk b
  rw [ho,hk b]
  intro ε hε
  exact ⟨0,0,by simpa using hε,by simp⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Column
end
