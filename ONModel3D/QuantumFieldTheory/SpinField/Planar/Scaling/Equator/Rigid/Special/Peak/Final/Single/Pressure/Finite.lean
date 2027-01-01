module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Identity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Reading.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Band.Bounds
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Price.Local
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A nonnegative perturbation with controlled total mass may be spread over the whole volume. Bound the partition ratio by the final magnetizations rather than by a count of occupied boxes. -/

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

def Finite (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : ℕ) (B K C : ℝ) : Prop :=
  ∀ (I : Finset Site) (a b : Site → ℝ), 0 ≤ a → 0 ≤ b →
    (∀ z, (a+b) z ≤ B / Report.unit ν s) →
    ((∑ i : ↥I, b i.val) * Report.unit ν s / (s:ℝ)^3 ≤ K) →
    Price.mean I a (Price.weight I b) ≤ C ∧ Price.mean I a (Price.weight I (-b)) ≤ C

theorem finite (hν : IsFreeBoundaryState betaChi ν) (hb : 0 ≤ B) (hk : 0 ≤ K) :
    ∃ C ≥ (1:ℝ), ∀ᶠ s : ℕ in atTop, Finite ν s B K C := by
  obtain ⟨C,hC,h⟩ := Dose.local_bound hν Current.bounded_twist hb
  refine ⟨exp (C*K),one_le_exp (mul_nonneg hC.le hk),?_⟩
  filter_upwards [h] with s hs I a b ha hp hi he
  rw [Shield.mean_weight,Shield.mean_weight]
  rcases I.eq_empty_or_nonempty with hr|⟨i,hi'⟩
  · subst I
    simp [Price.mass,Price.weight,Exterior.signal,one_le_exp (mul_nonneg hC.le hk)]
  let o : ↥I := ⟨i,hi'⟩
  let L := XY.freeCoupling betaChi I I
  have hl := XY.freeCoupling_nonneg NonGaussian.Threshold.betaChi_pos.le I I
  have hu : Price.mass I (a+b) / Price.mass I a ≤ exp (C*K) := by
    rw [Price.mass_formula o,Price.mass_formula o,induced,div_div_div_cancel_right₀
      (Dose.Z_pos (first o) (last o) L 0).ne']
    refine (div_le_iff₀ (Dose.Z_pos ..)).mpr (Dose.comparison (first o) (last o) ?_)
    refine le_trans (Finset.sum_le_sum (g := fun j : ↥I =>
      b j.val * (C * Report.unit ν s / (s:ℝ)^3)) ?_) ?_
    · intro j _
      rw [Pi.add_apply,add_sub_cancel_left]
      apply mul_le_mul_of_nonneg_left _ (hp j.val)
      exact (hs j.val I o _ hl le_rfl (a+b) (add_nonneg ha hp) (fun z _ => hi z)).1 j
        (by simpa using (mem_move j.val _).mpr (origin_mem (4*s)))
    rw [← Finset.sum_mul]
    exact le_trans (le_of_eq (by ring :
      (∑ j : ↥I, b j.val) * (C * Report.unit ν s / (s:ℝ)^3) =
        C*((∑ j : ↥I, b j.val)*Report.unit ν s / (s:ℝ)^3)))
      (mul_le_mul_of_nonneg_left he hC.le)
  exact ⟨hu,(div_le_div_of_nonneg_right (Price.mass_reverse o ha hp)
    (Price.mass_pos I a).le).trans hu⟩

end Pressure

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single
end
