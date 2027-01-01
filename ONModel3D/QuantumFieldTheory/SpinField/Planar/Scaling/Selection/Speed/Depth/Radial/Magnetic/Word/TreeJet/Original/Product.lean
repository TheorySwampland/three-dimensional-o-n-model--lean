module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Original.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Tower.Rows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Conditional independence on disjoint input sites gives an exact
product formula after sampling all bottom letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Finset WordJet PowerSeries
open scoped Classical

open Critical MeasureTheory NonGaussian Stress.Fixed
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart (Repeated)
open Chain.Scale.Report.Gain.Carrier (reader)
open Meet.Mixing.Private (observe array)
open UniqueCFT.Report (Reads Law)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {L m : ℕ}
    {S : Finset Site} {D E : Set Site} {ν : ProbabilityMeasure Ω}
    (Y : Kernel (↥S → A) I) (P : Sensor A 0 L)

namespace Kernel

variable {Y} {V : Kernel (↥S → A) J}

theorem cells_disjoint (he : Disjoint D E) : Disjoint (cells S D) (cells S E) :=
  disjoint_left.mpr fun _ h₁ h₂ => Set.disjoint_left.mp he
    (mem_filter.mp h₁).2 (mem_filter.mp h₂).2

omit [Fintype A] in
theorem Uses.join (h : Y.Uses D) (g : V.Uses E) : (Y.join V).Uses (D ∪ E) := by
  intro x y he
  simp only [Kernel.join,h x y (fun i hi => he i (.inl hi)),
    g x y (fun i hi => he i (.inr hi))]

theorem obs_join (h : Y.Uses D) (g : V.Uses E) (hd : Disjoint D E) (i : I) (l : J) (σ : Ω) :
    (Y.join V).obs P (i,l) σ = Y.obs P i σ * V.obs P l σ :=
  Law.array_disjoint (h.reads i) (g.reads l) (cells_disjoint hd)
    (fun a : ↥S => P.read σ a.val)

theorem value_join (h : Y.Uses D) (g : V.Uses E) (hd : Disjoint D E) (f : I → ℝ) (v : J → ℝ) :
    (Y.join V).value P (fun z => f z.1 * v z.2) = Y.value P f * V.value P v := by
  funext σ
  simp only [value,Pi.mul_apply,Fintype.sum_prod_type,obs_join P h g hd]
  rw [sum_mul]
  simp only [mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring

variable {ι : Type} [Fintype ι] [DecidableEq ι] {O : ι → Type} [∀ i, Fintype (O i)]
    {U : ι → Set Site} {T : ∀ i, Kernel (↥S → A) (O i)}

omit [Fintype A] in
theorem independent_uses (h : ∀ i, (T i).Uses (U i)) (he : ∀ i, U i ⊆ D) :
    (independent T).Uses D := by
  intro x y e
  funext z
  exact prod_congr rfl fun i _ => congrFun (h i x y (fun a ha => e a (he i ha))) _

omit [Fintype ι] in
private theorem prod_obs (h : ∀ i, (T i).Uses (U i))
    (hd : Pairwise fun i l => Disjoint (U i) (U l)) (y : ∀ i, O i) (σ : Ω) (s : Finset ι) :
    (array (reader P) S σ).mean (fun x => ∏ i ∈ s, (T i).prob x (y i)) =
      ∏ i ∈ s, (T i).obs P (y i) σ := by
  induction s using Finset.induction_on with
  | empty => simp [Law.mean,Law.total]
  | @insert i s hi ih =>
    let W := s.biUnion fun k => cells S (U k)
    have he : Disjoint (cells S (U i)) W :=
      disjoint_left.mpr fun x hx hy => by
        obtain ⟨k,hk,hx'⟩ := mem_biUnion.mp hy
        exact disjoint_left.mp (cells_disjoint (hd (show i ≠ k by rintro rfl; contradiction))) hx hx'
    have hr : Reads W (fun x => ∏ k ∈ s, (T k).prob x (y k)) := by
      intro x z e
      exact prod_congr rfl fun k hk => (h k).reads (y k) x z (fun a ha =>
        e a (mem_biUnion.mpr ⟨k,hk,ha⟩))
    simp only [prod_insert hi]
    rw [← ih]
    exact Law.array_disjoint ((h i).reads (y i)) hr he (fun a : ↥S => P.read σ a.val)

theorem obs_independent (h : ∀ i, (T i).Uses (U i))
    (hd : Pairwise fun i l => Disjoint (U i) (U l)) (y : ∀ i, O i) (σ : Ω) :
    (independent T).obs P y σ = ∏ i, (T i).obs P (y i) σ :=
  prod_obs P h hd y σ univ

theorem value_independent (h : ∀ i, (T i).Uses (U i))
    (hd : Pairwise fun i l => Disjoint (U i) (U l)) (f : ∀ i, O i → ℝ) :
    (independent T).value P (fun y => ∏ i, f i (y i)) = ∏ i, (T i).value P (f i) := by
  funext σ
  simp only [value,Finset.prod_apply,obs_independent P h hd,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i (y : O i) => (T i).obs P y σ * f i y)).symm

end Kernel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
