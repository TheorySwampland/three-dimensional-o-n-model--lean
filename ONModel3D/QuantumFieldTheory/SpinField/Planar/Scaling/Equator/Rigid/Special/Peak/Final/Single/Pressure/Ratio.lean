module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Pressure.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The exact sum of the cell weights converts the integral norm to the susceptibility unit. This works on every graph covering the integrated direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (CompactSource PositiveSource Pricing Rate)
open Price (Paid Hole)
open Source.Expansion (Schedule affine Series)
open scoped Classical

variable {F : Frame} {B C D K M H L U X₀ A a u v d q b r l γ t ε : ℝ}
    {f g ω : Point 2 → ℝ} {x y : Point 2} {z : Site} {P : Pricing F.ν B}
    {Y X : Observable} {I : Finset Site}

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction.WallGate
open Stress.Fixed.Gap Stress.Fixed.Gap.Screen Stress.Fixed.Gap.Screen.Positive
open Equator.Quiet.Profile.Insertion (expense unit_cost)

namespace Pressure

def Small (g : Point 2 → ℝ) := PositiveSource g 1 ∧ (∫ x, g x) ≤ 1

theorem Small.blank (h : Small g) (F : Frame) (u : ℝ) (z : Site) : Small (F.blank u z g) :=
  ⟨h.1.blank F _ _,(integral_mono (h.1.blank F u z).integrable h.1.integrable
    (Frame.blank_le h.1.nonneg F u z)).trans h.2⟩

theorem sum (hρ : 0 < F.ρ) (hg : Small g) (hi : F.CoversField g I) :
    (∑ i : ↥I, F.site g i.val) ≤ (amp F.ν F.t)⁻¹ := by
  rw [Finset.sum_coe_sort I (F.site g)]
  unfold Frame.site
  rw [← Finset.sum_div,← integral_finsetSum I (fun z _ => Frame.site_integrable hρ
    hg.1.integrable z)]
  refine le_trans ?_ (div_le_div_of_nonneg_right hg.2 (amp_pos F.ν F.t).le |>.trans_eq
    (one_div _))
  apply le_of_eq
  congr 1
  apply integral_congr_ae
  exact .of_forall fun x => by
    change (∑ i ∈ I, g x * F.fraction x i) = g x
    rw [← Finset.mul_sum]
    by_cases hx : g x = 0
    · rw [hx,zero_mul]
    rw [Frame.fraction_sum hρ (hi x hx),mul_one]

def Ratio (F : Frame) (B C : ℝ) :=
  ∀ {f g : Point 2 → ℝ}, PositiveSource f B → Small g →
    ∀ {I}, F.CoversField g I → Price.Exponential I (F.site f) (F.field g) 1 C

theorem cost (hν : IsFreeBoundaryState betaChi F.ν)
    (ha : F.cellUnit * Report.unit F.ν ⌈exp F.t⌉₊ ≤ K) (hρ : 0 < F.ρ)
    (hg : Small g) (hi : F.CoversField g I) :
    (∑ i : ↥I, ((2:ℝ) • F.site g) i.val) * Report.unit F.ν ⌈exp F.t⌉₊ /
      (⌈exp F.t⌉₊:ℝ)^3 ≤ 2*K := by
  let s := ⌈exp F.t⌉₊
  have hs : 0 < s := Nat.ceil_pos.mpr (exp_pos _)
  have hu := Report.unit_pos hν hs
  have hp := amp_pos F.ν F.t
  have hb : exp F.t ≤ (s:ℝ) := Nat.le_ceil _
  have hh := sum hρ hg hi
  simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
  calc
    _ ≤ 2*(amp F.ν F.t)⁻¹*Report.unit F.ν s / (exp F.t)^3 := by gcongr
    _ = 2*(F.cellUnit*Report.unit F.ν s) := by unfold Frame.cellUnit; ring
    _ ≤ 2*K := mul_le_mul_of_nonneg_left ha (by norm_num)

theorem ratio (hν : IsFreeBoundaryState betaChi ν) (hb : 0 ≤ B) :
    ∃ C > (0:ℝ), ∃ n : ℕ, ∀ {F : Frame}, F.ν = ν → 0 ≤ F.t → 0 < F.ρ →
      n ≤ ⌈exp F.t⌉₊ → Ratio F B C := by
  obtain ⟨K,hK,hk⟩ := unit_cost hν
  obtain ⟨C,hC,hc⟩ := finite hν (show 0 ≤ (B+2)*K by positivity)
    (show 0 ≤ 2*K by positivity)
  obtain ⟨n,hn⟩ := eventually_atTop.mp hc
  refine ⟨2*C,by positivity,n,?_⟩
  intro F hF ht hρ hs f g hf hg I hi
  subst ν
  let s := ⌈exp F.t⌉₊
  have ha : F.cellUnit * Report.unit F.ν s ≤ K := by
    simpa only [s,Frame.cellUnit,one_mul,expense,one_rpow,mul_one] using
      hk F.t 1 ⟨one_pos,le_rfl⟩ (by rw [one_mul]; exact one_le_exp ht)
  have hu := Report.unit_pos hν (show 0 < s from Nat.ceil_pos.mpr (exp_pos _))
  let b := (2:ℝ) • F.site g
  have hl := hn s hs I (F.site f) b (Frame.site_nonneg hρ hf.nonneg)
    (smul_nonneg two_pos.le (Frame.site_nonneg hρ hg.1.nonneg))
  have hx : ∀ z, (F.site f + b) z ≤ (B+2)*K / Report.unit F.ν s := by
    intro z
    rw [le_div_iff₀ hu]
    change (F.site f z + 2*F.site g z)*_ ≤ _
    refine (mul_le_mul_of_nonneg_right (add_le_add (hf.site_le hρ z)
      (mul_le_mul_of_nonneg_left (hg.1.site_le hρ z) two_pos.le)) hu.le).trans ?_
    rw [one_mul,← add_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left ha (by positivity)
  obtain ⟨hd,he⟩ := hl hx (cost hν ha hρ hg hi)
  rw [hi.probe hρ hg.1.integrable]
  have hp := Price.probe_bounded I (F.site g)
  have hw := Price.weight_bounded I b
  have hv := Price.weight_bounded I (-b)
  refine ⟨⟨one_pos,le_rfl⟩,hp,(Price.mean_mono I _ (Price.envelope_bounded hp 1)
    (hw.add hv) ?_).trans ?_⟩
  · intro σ
    have h₁ : Price.probe I b σ = 2 * Price.probe I (F.site g) σ := by
      simp only [Price.probe,b,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
    have h₂ : Price.probe I (-b) σ = -Price.probe I b σ := by
      simp only [Price.probe,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]
    rw [Price.envelope,Pi.add_apply,Price.weight_eq_exp,Price.weight_eq_exp,h₂,h₁,div_one,
      show 2 * |Price.probe I (F.site g) σ| = |2*Price.probe I (F.site g) σ| by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]]
    exact Real.exp_abs_le _
  rw [Price.mean_add I _ hw hv,two_mul]
  exact add_le_add hd he

end Pressure

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single
end
