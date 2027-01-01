module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Lift.Rows
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Opening
import Mathlib.Tactic.Ring

/-! On one site the full block reads precisely the parent mark. On a disjoint pair or a site with a separated thin report the two private readings can be lifted together. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Lift

open Filter Finset Real TreeJet WordJet PowerSeries Reference
open Meet.Reading (project)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Expansion ℕ A X} {s k j m b N : ℕ} {n : ℤ} {x : X}
    {S T : Finset Site} {K : Channel b A} {r η M : ℝ}

open UniqueCFT.Report (Law)
open Survey.History (embed support_mono)
open Meet.Erase (inputs rows)
open Entry (Ring support sample Output)
open Letter.Packet.Field.Overlap (marginal)

variable [Nonempty A] {K₀ : Channel (width m) A}
    {I J ι : Type} [Fintype I] [Fintype J] [Fintype ι] [DecidableEq ι]

open Expense (pointKernel point_uses point_report)

def single (z : Site) : Entry.Ring := (0,{z})

def at_site (z : Site) (f : A → Direction) (x : Output A (single z)) :=
  f (x ⟨z,mem_singleton_self _⟩)

theorem point (K₀ : Channel (width m) A) {z : Site}
    (h : z ∈ S) (e : support K₀ (single z) ⊆ T)
    (w : Site → A) (f : A → Direction) :
    report (block K₀ S) (report (pointKernel A ⟨z,h⟩) f) (view (K₀.support S) w) =
      report (sample K₀ (single z) e) (at_site z f) (view T w) := by
  let q := fun i : ↥S => K₀.rule ((view (K₀.support S) w) ∘ K₀.address i)
  have hz : ({z} : Finset Site) ⊆ S := singleton_subset_iff.mpr h
  ext n
  simp only [report,block,map_sum,coeff_C_mul,pointKernel,ite_mul,one_mul,zero_mul,
    sum_ite_eq,mem_univ,ite_true]
  exact marginal q (embed hz)
    (fun y => coeff n (f (y ⟨z,mem_singleton_self _⟩)))

theorem pair (K₀ : Channel (width m) A) {z v : Site}
    (hz : z ∈ S) (hv : v ∈ S) (hd : z ≠ v)
    (e : support K₀ (single z) ⊆ T) (e' : support K₀ (single v) ⊆ T)
    (w : Site → A) (f g : A → Direction) :
    report (block K₀ S) ((report (pointKernel A ⟨z,hz⟩) f) *
      report (pointKernel A ⟨v,hv⟩) g) (view (K₀.support S) w) =
      (report (sample K₀ (single z) e) (at_site z f) *
        report (sample K₀ (single v) e') (at_site v g)) (view T w) := by
  rw [split K₀ (point_uses A ⟨z,hz⟩) (point_uses A ⟨v,hv⟩)
    (Set.disjoint_singleton.mpr hd),point K₀ hz e w f,point K₀ hv e' w g,Pi.mul_apply]

theorem joint (K₀ : Channel (width m) A) {z : Site} (R : Entry.Ring)
    (hz : z ∈ S) (h : support K₀ R ⊆ S) (hd : z ∉ support K₀ R)
    (e : support K₀ (single z) ⊆ T) (e' : support K₀ (deeper R) ⊆ T)
    (w : Site → A) (f : A → Direction) (g : Output A R → Direction) :
    report (block K₀ S) (report (pointKernel A ⟨z,hz⟩) f * report (sample K₀ R h) g)
      (view (K₀.support S) w) =
      (report (sample K₀ (single z) e) (at_site z f) *
        report (sample K₀ (deeper R) e') g) (view T w) := by
  rw [split K₀ (point_uses A ⟨z,hz⟩) (Entry.sample_uses h)
    (Set.disjoint_singleton_left.mpr hd),point K₀ hz e w f,report_row K₀ R h e' w g,Pi.mul_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Lift
end
