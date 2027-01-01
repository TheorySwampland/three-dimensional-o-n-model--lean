module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Ancestry

/-! Control the cardinality of the single sheet, the logarithmic term and its fourth moment by fixed exponential rates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar

open Critical Reference Finset Filter Real
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (combine extent width_extent)
open Magnetic.Word.Cross (gap Place)
open scoped Classical Topology

variable {j B m H t N k : ℕ} {u : Site} {C c : ℝ}


variable {f g : ℕ → ℝ}

open Screen (fee price bill)
open Grows (const)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)

theorem Grows.mono (hf : Grows f) (hn : ∀ i, 0 ≤ g i) (h : ∀ i, g i ≤ f i) :
    Grows g := by
  obtain ⟨d,hd⟩ := hf.bound
  exact ⟨hn,d,hd.mono fun i hi => (h i).trans hi⟩

theorem linear (C : ℝ) : Grows (fun j => exp (C*j)) := by
  obtain ⟨d,hd⟩ := exists_nat_gt C
  refine ⟨fun _ => (exp_pos _).le,d,?_⟩
  exact Eventually.of_forall fun i => (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hd.le (Nat.cast_nonneg i))).trans_eq (growth_eq ..).symm

theorem shifted (C : ℝ) : Grows (fun j => exp (C*(1+j:ℝ))) := by
  simpa only [mul_add,mul_one,exp_add] using (const (exp_pos C).le).mul (linear C)

theorem radius_bound (B m : ℕ) : Grows (fun j => (radius B m j:ℝ)) :=
  ((shifted (capacity B m)).add (const zero_le_one)).mono (fun _ => Nat.cast_nonneg _)
    (fun _ => (Nat.ceil_lt_add_one (exp_pos _).le).le)

def count (D : ℕ) := (univ : Finset (Option ↥(box D))).card

theorem count_bound (B m : ℕ) : Grows (fun j => (count (radius B m j):ℝ)) := by
  simp only [count,card_univ,Fintype.card_option,Fintype.card_coe,box_card,
    Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]
  exact ((((const zero_le_two).mul (radius_bound B m)).add (const zero_le_one)).pow 3).add
    (const zero_le_one)

theorem fee_bound (k : ℕ) (hf : Grows f) : Grows (fun j => fee k (f j)) :=
  (const (show 0 ≤ bill k^(k*(k*4)) by unfold bill; positivity)).mul hf

theorem price_bound (B m k : ℕ) (hf : Grows f) :
    Grows (fun j => price (radius B m j) k (f j)) :=
  ((((count_bound B m).add (const zero_le_one)).pow (k*4+1)).mul
    ((const (by positivity : 0 ≤ (k+1:ℝ)^(k*4))).mul (fee_bound k hf))).mul
      (const (by positivity : 0 ≤ exp 1 ^ 4))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar
end
