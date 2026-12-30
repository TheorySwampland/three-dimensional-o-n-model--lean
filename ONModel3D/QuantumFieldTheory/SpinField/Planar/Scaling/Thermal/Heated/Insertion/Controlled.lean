module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Coefficient
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Coefficient.Convergence
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest.Integral
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest.Tail
import Mathlib.Tactic.NormNum

/-! The series of corrected words with fixed bonds are controlled at every
order and have a common limit along all moving data. They may be read at a
dose that moves with the mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation PowerSeries
open StatisticalMechanics.PhaseDiagram (LatticeBond)
open Exterior hiding insertion truncate
open Exterior.Forest (Spaced Pinned pinnedSites)
open Exterior.Coefficient (grid_marks)
open Dose (term value)
open Dose.Forest (mass exponent gain)
open Exclusion.Wall (summable_at_dose)
open scoped Topology

/-- Bonds near Z with directions e and magnetic sites near X on one mesh. -/
structure Approach {q k : ℕ} (u : ℕ → ℕ) (hu : ∀ i, 0 < u i) (Z : Config 2 q)
    (e : Fin q → Fin 3) (X : Config 2 (k+k)) (z : ℕ → Fin q → LatticeBond)
    (w : ℕ → Config 2 (k+k)) : Prop where
  bonds : marks u hu z Z e
  sites : Tendsto w atTop (𝓝 X)

theorem controlled_moving {P : ℕ → PowerSeries ℝ} {a s : ℕ → ℝ} {t : ℝ} (h : Controlled P a)
    (hs : Tendsto s atTop (𝓝 t)) :
    (∀ᶠ i in atTop, Summable (term (P i) (s i))) ∧
      Tendsto (fun i => value (P i) (s i)) atTop (𝓝 (total a t)) := by
  obtain ⟨⟨C,hC,c,hc,hb⟩,ha⟩ := h
  refine ⟨hb.mono fun i hi => summable_at_dose hC hc hi (s i),?_⟩
  let L := |t| + 1
  have hL : 0 ≤ L := by positivity
  have hm (n : ℕ) : 0 ≤ Exclusion.majorant C c n := by unfold Exclusion.majorant; positivity
  have hsum : Summable (fun n => L^n * Exclusion.majorant C c n) := by
    have h := summable_at_dose hC hc (A := PowerSeries.mk (Exclusion.majorant C c))
      (fun n => by rw [coeff_mk,Real.norm_of_nonneg (hm n)]) L
    exact h.congr fun n => by rw [term,coeff_mk]
  refine tendsto_tsum_of_dominated_convergence hsum (fun n => (hs.pow n).mul (ha n)) ?_
  filter_upwards [hb,hs.abs.eventually_le_const (lt_add_one |t|)] with i hi hi' n
  rw [term,norm_mul,norm_pow,Real.norm_eq_abs]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hi' n) (hi n) (norm_nonneg _) (pow_nonneg hL n)

variable {ν : State} {S : LatticeFamily} {p : RealTest} {u v : ℕ → ℕ}
    {hu : ∀ i, 0 < u i} {hv : ∀ i, 0 < v i} {k q : ℕ} {X : Config 2 (k+k)} {Z : Config 2 q}
    {e : Fin q → Fin 3} {z z' : ℕ → Fin q → LatticeBond} {w w' : ℕ → Config 2 (k+k)}

private theorem small : exponent (11/4) 12 < 3 := by norm_num [exponent]

private theorem positions (hs : StrictMono u) (h : Approach u hu Z e X z w) :
    Tendsto (fun i j => Stress.position (reciprocal (u i) (hu i))
      (Fin.append (z i) (pinnedSites (u i) (hu i) (w i)) j).1) atTop (𝓝 (Fin.append Z X)) := by
  refine tendsto_pi_nhds.mpr fun j => ?_
  induction j using Fin.addCases with
  | left j =>
    simp only [Fin.append_left]
    exact tendsto_pi_nhds.mp h.bonds.2 j
  | right j =>
    simp only [Fin.append_right]
    have ha : Tendsto (fun i => (reciprocal (u i) (hu i)).val) atTop (𝓝 0) :=
      vanishing_reciprocal hs hu
    refine (tendsto_pi_nhds.mp h.sites j).congr_dist
      (squeeze_zero (fun i => dist_nonneg) (fun i => ?_) ha)
    rw [dist_comm]
    exact rounded_dist (reciprocal (u i) (hu i)) (w i j)

/-- The inputs at the critical point which are shared by the two meshes. -/
structure Meshes (ν : State) (S : LatticeFamily) (hS : IsRawField S) (p : RealTest)
    (u : ℕ → ℕ) (hu : ∀ i, 0 < u i) (v : ℕ → ℕ) (hv : ∀ i, 0 < v i) : Prop where
  free : IsFreeBoundaryState betaChi ν
  nonzero : p ≠ 0
  recovers : Bond.Recovers ν hS p
  isotropic : Axis.Isotropic ν
  flow : ∃ (k : ℕ) (C : ℝ), 0 < C ∧ Dose.Transport.Flow ν k C
  first : StrictMono u
  second : StrictMono v
  joint : Joint ν hS p u hu v hv
  prepared : Prepared ν hS p u hu v hv
  spins : Spins ν hS p u hu v hv

variable {hS : IsRawField S}

theorem Meshes.controlled {e' : Fin q → Fin 3} (m : Meshes ν S hS p u hu v hv) (M : ℕ)
    (hi : Function.Injective (Fin.append Z X)) (hb : ∀ i, ‖Fin.append Z X i‖ < 1)
    (h : Approach u hu Z e X z w) (h' : Approach v hv Z e' X z' w') :
    ∃ a : ℕ → ℝ,
      Controlled (fun i => pinnedSeries ν (Unit.T ν) (M+1) (u i) 12 (z i)
        (Exterior.insertion ν S p (u i) (hu i) (w i))) a ∧
      Controlled (fun i => pinnedSeries ν (Unit.T ν) (M+1) (v i) 12 (z' i)
        (Exterior.insertion ν S p (v i) (hv i) (w' i))) a := by
  obtain ⟨_,_,hc,hf⟩ := m.flow
  have side {a : ℕ → ℕ} {ha : ∀ i, 0 < a i} {e : Fin q → Fin 3} {y : ℕ → Fin q → LatticeBond}
      {x : ℕ → Config 2 (k+k)} (hs : StrictMono a) (g : Approach a ha Z e X y x) :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ A > (0:ℝ), ∀ᶠ i in atTop,
        Spaced (a i) δ (Fin.append (y i) (pinnedSites (a i) (ha i) (x i))) ∧
        ∀ n : ℕ, Pinned (M+1) (a i) 12 (11/4) A
          (Fin.append (y i) (pinnedSites (a i) (ha i) (x i)))
          (pinned ν (Unit.T ν) (M+1) (a i) 12 (y i)
            (Exterior.insertion ν S p (a i) (ha i) (x i)) (n := n)) := by
    obtain ⟨δ,hδ,hδ',hsp⟩ := spaced_moving ha hi hb
    obtain ⟨A,hA,he⟩ := estimate m.free hS m.nonzero m.recovers hc hf (M+1) q k hδ hδ'
    refine ⟨δ,hδ,hδ',A,hA,?_⟩
    filter_upwards [hsp _ (positions hs g),hs.tendsto_atTop.eventually he] with i hi' hi''
    exact ⟨hi',hi'' (ha i) (y i) (x i) hi'⟩
  obtain ⟨δ,hδ,hδ',A,hA,hA'⟩ := side m.first h
  obtain ⟨η,hη,hη',B,hB,hB'⟩ := side m.second h'
  have hdis (i : Fin q) (l : Fin (k+k)) : Z i ≠ X l := fun he => by
    have := hi (a₁ := i.castAdd (k+k)) (a₂ := l.natAdd q) (by
      rw [Fin.append_left,Fin.append_right,he])
    have h₁ := congrArg Fin.val this
    simp only [Fin.val_castAdd,Fin.val_natAdd] at h₁
    omega
  have hZ : Function.Injective Z := fun i j he => Fin.castAdd_injective q (k+k)
    (hi (by rw [Fin.append_left,Fin.append_left,he]))
  have hX : Function.Injective X := fun i j he => Fin.natAdd_injective (k+k) q
    (hi (by rw [Fin.append_right,Fin.append_right,he]))
  have hbZ (i : Fin q) : ‖Z i‖ < 1 := by
    have := hb (i.castAdd (k+k))
    rwa [Fin.append_left] at this
  have hsame (n : ℕ) := Exterior.Coefficient.Grid.same (M := M) (n := n) (X := Fin.append Z X)
    hu hv m.first.tendsto_atTop m.second.tendsto_atTop
    (fun i => pinned ν (Unit.T ν) (M+1) (u i) 12 (z i)
      (Exterior.insertion ν S p (u i) (hu i) (w i)))
    (fun i => pinned ν (Unit.T ν) (M+1) (v i) 12 (z' i)
      (Exterior.insertion ν S p (v i) (hv i) (w' i)))
    (fun ε hε => by
      obtain ⟨L,hL,hh⟩ := Exterior.Forest.uniform_tail (M+1) n (q+(k+k)) (by norm_num : 0 < 12)
        (by norm_num) small hA hδ hδ' hε
      exact ⟨L,hL,hA'.mono fun i hi => hh _ (hu i) _ hi.1 _ (hi.2 n)⟩)
    (fun ε hε => by
      obtain ⟨L,hL,hh⟩ := Exterior.Forest.uniform_tail (M+1) n (q+(k+k)) (by norm_num : 0 < 12)
        (by norm_num) small hB hη hη' hε
      exact ⟨L,hL,hB'.mono fun i hi => hh _ (hv i) _ hi.1 _ (hi.2 n)⟩)
    (fun Y hY hd hy _ j => by
      have hYZ (i l) : Y i ≠ Z l := by
        have := hd i (l.castAdd (k+k))
        rwa [Fin.append_left] at this
      have hYX (i l) : Y i ≠ X l := by
        have := hd i (l.natAdd q)
        rwa [Fin.append_right] at this
      have hmarks {a : ℕ → ℕ} {ha : ∀ i, 0 < a i} {e : Fin q → Fin 3} {y : ℕ → Fin q → LatticeBond}
          (hs : StrictMono a) (g : marks a ha y Z e) :
          marks a ha (fun i => Fin.append (Exterior.Coefficient.Grid.bonds ha i j Y) (y i))
            (Fin.append Y Z) (Fin.append j e) := by
        have hr := grid_marks ha hs.tendsto_atTop Y j
        refine ⟨fun i l => ?_,tendsto_pi_nhds.mpr fun l => ?_⟩
        · induction l using Fin.addCases with
          | left l => simp only [Fin.append_left]; exact hr.1 i l
          | right l => simp only [Fin.append_right]; exact g.1 i l
        induction l using Fin.addCases with
        | left l => simp only [Fin.append_left]; exact tendsto_pi_nhds.mp hr.2 l
        | right l => simp only [Fin.append_right]; exact tendsto_pi_nhds.mp g.2 l
      obtain ⟨c,hc⟩ := kernel_common (M := M) m.free m.first m.second m.joint m.prepared
        m.isotropic m.spins hX (Y := Fin.append Y Z)
        (Fin.append_injective_iff.mpr ⟨hY,hZ,fun i l => hYZ i l⟩)
        (fun i l => by
          induction i using Fin.addCases with
          | left i => rw [Fin.append_left]; exact hYX i l
          | right i => rw [Fin.append_right]; exact hdis i l)
        (fun i => by
          have hM : (0:ℝ) ≤ M := Nat.cast_nonneg M
          induction i using Fin.addCases with
          | left i => rw [Fin.append_left]; exact hy i
          | right i =>
            rw [Fin.append_right]
            exact ((hbZ i).trans_le (le_add_of_nonneg_left hM)).ne)
      refine ⟨c,((hc _).1 _ w (hmarks m.first h.bonds) h.sites).congr fun i => ?_,
        ((hc _).2 _ w' (hmarks m.second h'.bonds) h'.sites).congr fun i => ?_⟩
      · exact (pinned_kernel ν S p M (u i) (hu i) (w i) (z i) _).symm
      exact (pinned_kernel ν S p M (v i) (hv i) (w' i) (z' i) _).symm)
  choose f hf₁ hf₂ using hsame
  obtain ⟨D,hD,hD'⟩ := Exterior.Forest.coefficient_bound (M+1) (q+(k+k)) (by norm_num : 0 < 12)
    (by norm_num) small hA hδ hδ'
  obtain ⟨E,hE,hE'⟩ := Exterior.Forest.coefficient_bound (M+1) (q+(k+k)) (by norm_num : 0 < 12)
    (by norm_num) small hB hη hη'
  have hg : 0 < gain (11/4) 12 := by norm_num [gain]
  refine ⟨fun n => f n / n.factorial,⟨⟨D,hD,_,hg,?_⟩,fun n => ?_⟩,⟨⟨E,hE,_,hg,?_⟩,fun n => ?_⟩⟩
  · filter_upwards [hA'] with i hi n
    rw [pinnedSeries,coeff_mk]
    exact hD' n _ (hu i) _ hi.1 _ (hi.2 n)
  · simp_rw [pinnedSeries,coeff_mk]
    exact (hf₁ n).div_const _
  · filter_upwards [hB'] with i hi n
    rw [pinnedSeries,coeff_mk]
    exact hE' n _ (hv i) _ hi.1 _ (hi.2 n)
  simp_rw [pinnedSeries,coeff_mk]
  exact (hf₂ n).div_const _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion
end
