module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Fund
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Marker
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Pair
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The payer supplies the sharp normalized moment of the marked point and a deterministic bound for the normalized pair, on the common cylinder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense

set_option maxHeartbeats 1400000

open Critical Filter Finset Real Reference TreeJet WordJet PowerSeries
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Survey (extentBox thickness shell Index Sensed axis)
open Layout (budget diameter smallBox outer)
open Recovery.Letter.Restart.Symmetry (Group3)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m g j k n L : ℕ}
    {K : Channel (width m) A} {w : List Signal.Mark}
    {Q : Model (↥(box (extentBox m j)) → A)}
    {ν : State} {ε X Z H M U C₀ : ℝ} {v : Price ν m ε}
    {β : Group3 →* Equiv.Perm A} {mark : Fin 2 → A → ℝ}
local notation "Y" => shell m g (thickness 4 j)
local notation "V" => Survey.sites K Y w
local notation "B" => budget m 1
local notation "S" => box (extentBox m j)
namespace Record
variable (h : Record K g j w) (i : Index w)
local notation "a" => w.get i
local notation "d" => diameter (aperture m g) a
local notation "D" => (Prod.fst (Prod.snd (w.get i)) : ℕ)
local notation "r" => axis D

variable {h i}
local notation "f" => fun z => C (mark 0 z)
local notation "P₀" => pointKernel (U := box (extentBox m j)) A (Subtype.mk 0 (Position.point (Record.zero h i)))
local notation "P₁" => pointKernel (U := box (extentBox m j)) A (Subtype.mk r (Position.point (Record.axial h i)))
local notation "P₂" => pointKernel (U := box (extentBox m j)) A (Subtype.mk (Prod.fst a) (Position.point (Record.fits h i)))

theorem Fund.reference (b : Fund h i β mark Q k n M X Z H)
    (hc : Q.price (((h.zero i).read h.interior).join ((h.axial i).read h.interior)) k 1 ≤ X) :
    testNorm k 1 (C ((H^2)⁻¹) * Q.law (report P₀ f * report P₁ f)) ≤ X^10 := by
  obtain ⟨u,hu⟩ := b.supply (h.zero i)
  obtain ⟨v,hv⟩ := b.supply (h.axial i)
  have hp : 0 ≤ X^4*H := mul_nonneg (by positivity) b.positive.le
  have h₁ := hu.test (h.axis_uses i) f (zero_le_one.trans b.marker)
    (fun z => by simpa only [testNorm,radius_C,realNorm_eq] using b.upper 0 z) 0
  have h₂ := hv.test (h.zero_uses i) (u 0) hp (hu.bound 0) 0
  rw [mul_one] at h₁ h₂
  rw [mul_comm (report P₁ f),mul_comm (report _ (v 0))] at h₂
  exact pair_density b.large b.coarse b.positive b.marker b.paid h₁ h₂
    (pair_bound hp (hu.bound 0) (hv.bound 0) hc)

variable [Nonempty A]

theorem charge (h : Record K g j w) (i : Index w) (Q : Model (StateSpace A m j))
    (o : Survey.Output Y w A i) : 0 < Q.charge (h.thin i) o :=
  sum_pos (fun x _ => mul_pos (Q.positive x) (UniqueCFT.Report.Law.positive _ o)) univ_nonempty

theorem Fund.terminal (b : Fund h i β mark Q k n M X Z H)
    (hc : Q.price ((h.thin i).join P₂) k (2*n) ≤ X)
    (ht : Q.price ((h.thin i).join ((h.fits i).read h.interior)) k n ≤ X) :
    (∑ o, Q.charge (h.thin i) o * testNorm k 1
      (numerator Q P₂ (h.thin i) (fun z => C (mark a.2.2 z)) H o)^n) ≤ X^(5*n+2) := by
  obtain ⟨u,hu⟩ := b.supply (h.fits i)
  have he := hu.away (h.thin_uses i) a.2.2
  rw [mul_one] at he
  exact marked_moment b.large b.coarse b.positive (b.marker.trans b.paid)
    (h.charge i Q) (fun z => by
      simpa only [testNorm,radius_C,realNorm_eq] using (b.upper a.2.2 z).trans b.paid)
      (hu.bound a.2.2) hc ht he

end Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense
end
