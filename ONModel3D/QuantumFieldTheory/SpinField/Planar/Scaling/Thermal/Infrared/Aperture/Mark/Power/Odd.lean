module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Power.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Weaken
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Label.Couple

/-! Use the labelled odd-cut formula before summing endpoint pairs.
Coincidence of the two ordinary endpoints is allowed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Power

open Filter
open scoped Topology InnerProductSpace

open NonGaussian Bridge Bridge.Arm Bridge.Chain
open StatisticalMechanics.PhaseDiagram MeasureTheory
open Threshold (axial)
open Qualification (amplitude)
open Relative.Weak (Spaced)
open Dipole.Label (Far)
open scoped ENNReal Classical

variable {N D m l r v i j n k : ℕ} {B : Finset Site} {o : Site}
    {C : ℝ} (τ : Length.Band)
local notation "ν" => XY.freeState τ
local notation "G" => Clock.graph τ N


theorem origin (N : ℕ) : (0:Site) ∈ box N := by simp [Critical.mem_box_norm]

abbrev field (N : ℕ) := Relative.clock (retract (origin N))

theorem vector (a : ↥(box N)) : retract (origin N) a.val = a :=
  Subtype.ext (retract_val (origin N) a.property)

theorem apart (hD : 0 < D) (hC : 0 ≤ C) (hm : Odd m)
    (h : Mark.Label.Double ν m D C)
    (hB : B ⊆ box N) (hr : 0 < r) (hl : D*r + 2*r ≤ l) (a b : ↥(box N)) :
    Apart (field N) (Marked.law G 1 a b) a.val b.val B m l
      (C * (72 * amplitude ν (r/4))^m * (axial ν r + twoPoint ν (b.val-a.val))) := by
  intro x hx hs ha hb
  have hf := Relative.flow G (q := 1) zero_le_one le_rfl (A := box N) Subtype.val
    (fun _ hx => retract_val (origin N) hx) (vector a) (fun _ _ => rfl)
  have hn := Length.Return.Active.band τ
  have hp : 0 ≤ C * (72 * amplitude ν (r/4))^m * (axial ν r + twoPoint ν (b.val-a.val)) :=
    mul_nonneg (mul_nonneg hC (pow_nonneg (mul_nonneg (by norm_num)
      (Real.sqrt_nonneg _)) _)) (add_nonneg (hn.axial_nonneg r) (hn.twoPoint_nonneg _))
  have ht : Spaced (List.ofFn x) a.val (D*r) r := by
    refine ⟨hr,Nat.le_mul_of_pos_left _ hD,List.pairwise_ofFn.mpr ?_,?_⟩
    · exact fun _ _ hij => (Nat.cast_le.mpr hl).trans (hs hij.ne)
    intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    rw [Far,dist_comm]
    exact (Nat.cast_le.mpr (show 2*r ≤ l by omega)).trans (ha i)
  have he := hf.odd b.val b.property hm x (fun i => hB (hx i)) _ hp
  rw [Relative.family,vector] at he
  apply he
  intro X Y hxy hlen
  have hs' := Adaptive.spaced_perm ht hxy
  simp only [Pi.one_apply,Real.sqrt_one,one_mul]
  have hu (z : Site) (hz : z ∈ X++Y) : z ∈ B := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (hxy.mem_iff.mpr hz)
    exact hx i
  refine (Mark.read_source_le τ le_rfl (origin N) (fun z hz => hB (hu z hz))
    a.property b.property).trans (h hs' ?_ ?_ hlen)
  · intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (hxy.mem_iff.mpr hz)
    rw [Far,dist_comm]
    exact (Nat.cast_le.mpr (show 2*r ≤ l by omega)).trans (hb i)
  · rw [← List.length_append,← hxy.length_eq,List.length_ofFn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Power
end
