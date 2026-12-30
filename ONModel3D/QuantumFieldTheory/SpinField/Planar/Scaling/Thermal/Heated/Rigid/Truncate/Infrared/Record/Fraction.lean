module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Record.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Horizon.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction.Project
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius

/-! At a fixed fraction, the rounded legs fit disjoint windows proportional to the fraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR.Scale

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry Stress.Insertion.Radial
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row gibbsAverage)
open Dose.Leg (Geometry Magnetic)
open scoped Topology InnerProductSpace

variable {S : LatticeFamily} {Q : FieldLaw 2} {μ : Crossing.Spectrum} {Δ e h d γ : ℝ}

open Horizon.Plane (innerWord)
open Dose.Prediction (Clear)
open Finset

variable (m : Scale S Q Δ)

theorem atSite_norm (i : ℕ) (x : Site) : ‖m.atSite i x‖ = (m.u i:ℝ)⁻¹ * ‖x‖ :=
  norm_sample_site (reciprocal _ (m.pos i)) x

theorem atSite_add (i : ℕ) (x y : Site) :
    m.atSite i (x+y) = m.atSite i x + m.atSite i y := by
  funext k
  simp only [atSite,position,Pi.add_apply,Int.cast_add,mul_add]

theorem atSite_sub (i : ℕ) (x y : Site) :
    m.atSite i (x-y) = m.atSite i x - m.atSite i y := by
  funext k
  simp only [atSite,position,Pi.sub_apply,Int.cast_sub,mul_sub]

def innerWidth (t : ℝ) (i : ℕ) := ⌈2*t*m.u i⌉₊

theorem innerWidth_bounds {t : ℝ} (ht : UnitRadius t) :
    ∀ᶠ i in atTop, t*m.u i ≤ m.innerWidth t i ∧ m.innerWidth t i ≤ 2*m.u i ∧
      (m.innerWidth t i:ℝ) / m.u i ≤ 3*t := by
  filter_upwards [((tendsto_natCast_atTop_atTop.comp m.late).const_mul_atTop
    ht.1).eventually_ge_atTop 1] with i hi
  have hu : 0 < (m.u i:ℝ) := Nat.cast_pos.mpr (m.pos _)
  have hhi : t * m.u i ≤ m.u i := mul_le_of_le_one_left hu.le ht.2
  change 1 ≤ t*m.u i at hi
  have ht' := ht.1
  refine ⟨le_trans ?_ (Nat.le_ceil _),Nat.ceil_le.mpr ?_,(div_le_iff₀ hu).mpr ?_⟩
  · linarith only [hi]
  · push_cast
    linarith only [hhi]
  have h := Nat.ceil_lt_add_one (show 0 ≤ 2*t*(m.u i:ℝ) by positivity)
  unfold innerWidth
  linarith only [hi,h]

theorem inner_windows (a : Word) :
    ∃ q > (0:ℝ), ∀ t : ℝ, ∀ ht : UnitRadius t, ∀ᶠ i in atTop,
      let x := m.round (innerWord ht a) i
      let s := ⌊q*t*m.u i⌋₊
      let L := m.innerWidth t i
      (∀ j, x j ∈ box L) ∧ Clear x (fun _ => s) univ ∧
        ∀ j, move (x j) (box (s-1)) ⊆ box (L-1) := by
  have hp : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ j l, j ≠ l → δ < ‖a.point j - a.point l‖ := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun l => ?_
    by_cases hjl : j = l
    · exact .of_forall fun _ h => (h hjl).elim
    exact ((eventually_lt_nhds (norm_pos_iff.mpr (sub_ne_zero.mpr (a.distinct.ne hjl)))).filter_mono
      nhdsWithin_le_nhds).mono fun _ h _ => h
  obtain ⟨δ,hgap,hδ,hδ'⟩ := (hp.and (eventually_mem_set.mpr
    (Ioc_mem_nhdsGT (zero_lt_one' ℝ)))).exists
  let q := δ/20
  have hq : 0 < q := by unfold q; positivity
  refine ⟨q,hq,fun t ht => ?_⟩
  let x := m.round (innerWord ht a)
  have ht' := ht.1
  have hx (j : Fin a.length) :
      Tendsto (fun i => m.atSite i (x i j)) atTop (𝓝 (t • a.point j)) :=
    tendsto_pi_nhds.mp (m.tracks_round (innerWord ht a)) j
  have hin : ∀ᶠ i in atTop, ∀ j, ‖m.atSite i (x i j)‖ < t := by
    refine eventually_all.mpr fun j => (hx j).norm.eventually_lt_const ?_
    rw [norm_smul,Real.norm_of_nonneg ht'.le]
    exact mul_lt_of_lt_one_right ht' ((Collision.norm_le_radius _).trans_lt (a.inside j))
  have hout : ∀ᶠ i in atTop, ∀ j l, j ≠ l → t*δ <
      ‖m.atSite i (x i j) - m.atSite i (x i l)‖ := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun l => ?_
    by_cases hjl : j = l
    · exact .of_forall fun _ h => (h hjl).elim
    have hh : t*δ < ‖t • a.point j - t • a.point l‖ := by
      rw [← smul_sub,norm_smul,Real.norm_of_nonneg ht'.le]
      exact mul_lt_mul_of_pos_left (hgap j l hjl) ht'
    exact (((hx j).sub (hx l)).norm.eventually_const_lt hh).mono fun _ h _ => h
  filter_upwards [hin,hout,(m.fraction_top (mul_pos hq ht')).eventually_ge_atTop 1]
    with i hi ho hs
  let s := ⌊q*t*m.u i⌋₊
  let L := m.innerWidth t i
  have hu : 0 < (m.u i:ℝ) := Nat.cast_pos.mpr (m.pos _)
  have hl : 2*t*m.u i ≤ (L:ℝ) := Nat.le_ceil _
  have hL : 1 ≤ L := Nat.ceil_pos.mpr (by positivity)
  have hr : (s:ℝ) ≤ q*t*m.u i := Nat.floor_le (by positivity)
  have hr' : q*t*m.u i ≤ t*m.u i :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_left ht'.le
      (show q ≤ 1 by unfold q; linarith only [hδ'])) hu.le
  have hz (j) : ‖x i j‖ < t*m.u i := by
    have h := hi j
    rwa [atSite_norm,inv_mul_lt_iff₀ hu,mul_comm] at h
  have hpos : 1 ≤ (s:ℝ) := Nat.one_le_cast.mpr hs
  refine ⟨fun j => mem_box_norm.mpr ((hz j).le.trans (by linarith only [hl,hr,hr',hpos])),
    fun j _ => ⟨hs,fun l hjl => ?_⟩,fun j y hy => ?_⟩
  · have he := ho j l hjl
    rw [← atSite_sub,atSite_norm,lt_inv_mul_iff₀ hu] at he
    rw [dist_eq_norm]
    change 4*(s:ℝ)+4*s+2 < _
    have hqδ : (m.u i:ℝ)*(t*δ) = 20*(q*t*m.u i) := by unfold q; ring
    exact lt_trans (by linarith only [hqδ,hr,hpos]) he
  obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
  refine mem_box_norm.mpr ((norm_add_le _ _).trans
    ((add_le_add (hz j).le (mem_box_norm.mp hv)).trans ?_))
  change t*m.u i + ((s-1:ℕ):ℝ) ≤ ((L-1:ℕ):ℝ)
  rw [Nat.cast_sub hs,Nat.cast_sub hL]
  linarith only [hr,hr',hl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR.Scale
end
