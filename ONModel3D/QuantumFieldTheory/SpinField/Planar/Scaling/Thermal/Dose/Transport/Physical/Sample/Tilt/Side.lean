module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Tilt.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Along.Sides
import Mathlib.Tactic.FinCases
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! At fixed positive separation from the axial line both mirrors
see a uniformly bounded square of the entire source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Tilt

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Thermal.Exclusion Thermal.Exclusion.Wall
open Wall.Separation.Patch.Density
open Wall.Separation.Patch.Density.Retreat (AtSite Price)
open Stress.Fixed (IsBoundedObservable prediction)
open Selection.Threshold (Fiber)
open scoped Topology

variable {ι : Type} {l : Filter ι} {N : ι → ℕ} {y d B C : ℝ}
    {P : Fiber} {χ ψ : P.Charge} {Q : ι → Pair}

open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open PhaseDiagram.XY (freeState)
open Stiffness.Markov (lower upper)
open Stress.Fixed.Construction.Transfer (reflect group)
open Stress.Fixed.Shell.Slide (Local)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open Wall.Separation.Patch.Density.Retreat (price apart_axis)

local notation "μ" => freeState betaChi

private theorem local_depends {D : Set Site} {Z : SpinConfiguration 2 → ℝ} (h : Local D Z) :
    DependsOn Z D := by
  obtain ⟨_,_,_,hs,hz⟩ := h
  exact fun _ _ he => hz fun x hx => he x (hs hx)

private theorem together {k : Fin 3} {c : ℤ} {r : ℕ} {x z : Site} {X Y : Wall.Observable}
    (hx : AtSite r B x X) (hz : AtSite r B z Y)
    (hp : Price 2 r B C) (ha : x 2 + 16*r < z 2)
    (hh : (x k + 32*r ≤ c ∧ z k + 32*r ≤ c) ∨ (c + 32*r ≤ x k ∧ c + 32*r ≤ z k)) :
    reflect (Normal.axis k) vacuum (2*c) (fun σ => X σ * Y σ) (fun σ => X σ * Y σ) ≤ C := by
  obtain ⟨U,hU,hs,hb,he⟩ := hx
  obtain ⟨V,hV,ht,hb',hf⟩ := hz
  let v : Fin 2 → Site := ![x,z]
  let F : Fin 2 → Wall.Separation.Patch.Reading := ![U,V]
  have hu : (fun σ => X σ * Y σ) = group F v Finset.univ := by
    funext σ
    rw [he,hf,group,Fin.prod_univ_two]
    rfl
  rw [hu]
  apply hp
  · intro j
    fin_cases j
    · exact ⟨hU,hs,hb⟩
    · exact ⟨hV,ht,hb'⟩
  · intro i j hij
    have h := apart_axis ha
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact h
    · rw [dist_comm]
      exact h
    · exact (hij rfl).elim
  rcases hh with h|h
  · left
    intro i
    fin_cases i
    · exact h.1
    exact h.2
  right
  intro i
  fin_cases i
  · exact h.1
  exact h.2

theorem joint {X Y : Wall.Observable} {z : Site} {r : ℕ} {a : ℤ}
    (hx : AtSite r B 0 X) (hz : AtSite r B z Y)
    (hn : ∀ σ, 0 ≤ X σ) (hm : ∀ σ, 0 ≤ Y σ) (hp : Price 2 r B C)
    (hv : z 1 = 0) (hh : 32*(r:ℤ) ≤ a) (hz' : 32*(r:ℤ) ≤ z 2) (hr : 0 < (r:ℤ)) :
    Along.Cost μ 1 a (lower 1 a) (max 1 C) (fun σ => X σ * Y σ) ∧
    Along.Cost μ 1 (-a) (upper 1 (-a)) (max 1 C) (fun σ => X σ * Y σ) := by
  have h₀ : (0:Site) 2 + 16*r < z 2 := by rw [Pi.zero_apply]; omega
  have hc₀ : Continuous (fun σ => X σ * Y σ) := X.continuous.mul Y.continuous
  have h₄ : (0:Site) 1 + 32*r ≤ a := by rw [Pi.zero_apply]; omega
  have h₅ : z 1 + 32*r ≤ a := by rw [hv]; omega
  have h₆ : -a + 32*r ≤ (0:Site) 1 := by rw [Pi.zero_apply]; omega
  have h₇ : -a + 32*r ≤ z 1 := by rw [hv]; omega
  constructor
  · refine ⟨hc₀,(fun σ => mul_nonneg (hn σ) (hm σ)),?_,
      (together hx hz hp h₀ (.inl ⟨h₄,h₅⟩)).trans (le_max_right ..)⟩
    have hx' := local_depends (hx.low (i := 1) (c := a) (by omega))
    have hy' := local_depends (hz.low (i := 1) (c := a) (by omega))
    exact fun _ _ he => congrArg₂ (· * ·) (hx' he) (hy' he)
  refine ⟨hc₀,(fun σ => mul_nonneg (hn σ) (hm σ)),?_,
    (together hx hz hp h₀ (.inr ⟨h₆,h₇⟩)).trans (le_max_right ..)⟩
  have hx' := local_depends (hx.high (i := 1) (c := -a) (by omega))
  have hy' := local_depends (hz.high (i := 1) (c := -a) (by omega))
  exact fun _ _ he => congrArg₂ (· * ·) (hx' he) (hy' he)

theorem Priced.sides (h : Priced l N y Q) (hn : Tendsto N l atTop)
    (hy : 0 < y) {t : ℝ} (ht : 0 < t) :
    ∃ B ≥ (1:ℝ), ∀ᶠ i in l,
      Along.Cost μ 1 (cut t (N i)) (lower 1 (cut t (N i))) B (Q i).source ∧
      Along.Cost μ 1 (-cut t (N i)) (upper 1 (-cut t (N i))) B (Q i).source := by
  obtain ⟨s,hs,hu,h₁,h₂⟩ := price_scale ht hy
  obtain ⟨A,hA,h₃⟩ := h s hs hu
  obtain ⟨C,_,hc⟩ := Wall.Separation.Patch.Density.Retreat.price Current.bounded_twist 2 hA
  have hm := ((tendsto_nat_floor_mul_atTop _ hs).comp hn)
  refine ⟨max 1 C,le_max_left ..,?_⟩
  filter_upwards [h₃,hm.eventually hc,cut_pos hn hs] with i hi hp hr
  obtain ⟨hx,hz⟩ := hi
  let r := ⌊s*N i⌋₊
  let a := cut t (N i)
  let z := endSite y (N i)
  have hv : z 1 = 0 := by simp [z,endSite]
  have hw : z 2 = cut y (N i) := Pi.single_eq_same _ _
  have hh : 32*(r:ℤ) ≤ a := cut_bound hs h₁ _
  have hz' : 32*(r:ℤ) ≤ z 2 := hw.symm ▸ cut_bound hs h₂ _
  change 0 < (r:ℤ) at hr
  exact joint hx hz (Q i).near_nonneg (Q i).far_nonneg hp hv hh hz' hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Tilt
end
