module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Residue.Functional
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor.Contrast
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! For a single reported leg, redraw all other outputs conditionally on that leg. The redraw preserves the real joint distribution, including atoms of very small mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Residue

open Finset Filter Real WordJet PowerSeries Reference
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
open UniqueCFT.Report (Law)
open Profile (Panel base unitSeries)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : Panel A) (q : Law (↥T.sites → A))
    (g : T.Test → X → Direction) (x : X) (h : T.Test →ₗ[ℝ] Direction)
    {Z B M H D E η : ℝ} {k r j d : ℕ}

def mass (o : T.Ω) := q.mean (T.joint o)

def factor (o : T.Ω) (i : T.I) := mass T q o / q.mean (T.marginal o i)

def marginal (i : T.I) (o : T.Ω) : T.Test := factor T q o i • T.marginal o i

def marked (i : T.I) (o : T.Ω) : T.Test := factor T q o i • T.marked o i

structure Record (T : Panel A) (q : Law (↥T.sites → A)) (Z : ℝ) : Prop where
  joint : Reporting q T.atoms (mass T q) T.joint
  single : ∀ i ∈ T.legs, Reporting q T.atoms (mass T q) (marginal T q i)
  point : ∀ i ∈ T.legs, ∀ o ∈ T.atoms, ∀ y, |marked T q i o y| ≤ Z*marginal T q i o y
  pair : ∀ i ∈ T.legs, ∀ y, |T.pair i y| ≤ Z^2

open Meet.Mixing (mean)
open Meet.Taylor (table)
open Survey (Index sites panel margin singleDraw joint marker)
variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {b : ℕ} (K : Channel b A) (Y : Signal.Mark → ℕ × Finset Site)
    (m : Fin 2 → A → ℝ) (w : List Signal.Mark)
    (p : Letters A) (hp : ∀ S y, 0 < entries p S y)
local notation "W" => panel K Y m w
local notation "V" => sites K Y w
local notation "μ" => table p hp V

theorem normalize (i : Index w) (y : ↥V → A) :
    ∑ o, (mean p V (joint K Y w o) / mean p V (margin K Y w o i)) *
      margin K Y w o i y = 1 := by
  let f := fun z => (mean p V (singleDraw K Y w i z))⁻¹ * singleDraw K Y w i z y
  have hh := Survey.single_mass K Y w p i f
  have h : ∀ z, 0 < mean p V (singleDraw K Y w i z) :=
    fun z => Survey.mean_positive p (fun x => (Survey.draw K Y w i x).positive z)
  simp only [div_eq_mul_inv,mul_assoc]
  refine hh.trans ?_
  refine (sum_congr rfl ?_).trans ((Survey.single_channel K Y w i).total y)
  intro z _
  exact mul_inv_cancel_left₀ (h z).ne' _

set_option maxHeartbeats 1200000 in
theorem record (hZ : 0 ≤ Z) (hm : ∀ i z, |m i z| ≤ Z) : Record W μ Z := by
  have h₀ (o : Survey.Record Y w A) (i : Index w) :
      0 < factor W μ o i :=
    div_pos (Survey.mean_positive p (Survey.joint_pos K Y w o))
      (Survey.mean_positive p (Survey.margin_pos K Y w o i))
  have h₁ (i : Index w) (o : Survey.Record Y w A) (u : ↥V → A) :
      0 ≤ marginal W μ i o u := mul_nonneg (h₀ o i).le (Survey.margin_pos K Y w o i u).le
  refine ⟨⟨fun o _ u => (Survey.joint_pos K Y w o u).le,Survey.joint_sum K Y w,fun _ _ => rfl⟩,
    fun i _ => ⟨fun o _ => h₁ i o,normalize K Y w p i,?_⟩,?_,?_⟩
  · intro o _
    change (μ).mean (fun y => factor W μ o i * margin K Y w o i y) = mass W μ o
    rw [UniqueCFT.Report.Law.mean_const_mul]
    exact div_mul_cancel₀ _ (Survey.mean_positive p (Survey.margin_pos K Y w o i)).ne'
  · intro i _ o _ y
    have he : marked W μ i o y = marginal W μ i o y * marker K Y m w i y :=
      (mul_assoc ..).symm
    rw [he,abs_mul,abs_of_nonneg (h₁ i o y),mul_comm Z]
    exact mul_le_mul_of_nonneg_left (hm ..) (h₁ i o y)
  intro i _ y
  change |m 0 _ * m 0 _| ≤ _
  rw [abs_mul,pow_two]
  exact mul_le_mul (hm ..) (hm ..) (abs_nonneg _) hZ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Residue
end
