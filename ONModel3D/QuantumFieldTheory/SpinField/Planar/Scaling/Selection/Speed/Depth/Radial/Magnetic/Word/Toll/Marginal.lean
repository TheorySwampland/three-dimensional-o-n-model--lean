module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Toll.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Random.Variation

/-! The actual laws at each of the three smaller records are the exact marginals of the full one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Toll

open Critical Reference Finset PowerSeries WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (add triple outcome density stage Consistent outcome_nonneg)
open Magnetic.Word.Probe (Reads)
open Magnetic.Word.Trace (Post Near Path Support advance)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] [MeasurableSpace A]
    {m B j n : ℕ} {K : Channel (width m) A} {S T : Finset Site} {i : ℤ}
    {F : Kernel (↥S → A) I} {G : Kernel (↥T → A) J}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s k p : ℕ} {x : X}
    {q : Letters A} {M ε : ℝ}

open Magnetic.Word.Cross (Push)
variable {Y : Type} [Fintype Y] {D : Kernel (↥S → A) Y}
    {L : Kernel ((↥S → A) × Y) I} {R : Kernel ((↥S → A) × Y) J}


theorem left (q : Letters A) (D : Kernel (↥S → A) Y)
    (L : Kernel ((↥S → A) × Y) I) (R : Kernel ((↥S → A) × Y) J) (y : Y) (a : I) :
    Random.left (outcome q (triple D L R)) y a = outcome q (add D L) (y,a) := by
  unfold Random.left outcome
  rw [sum_comm]
  simp only [triple,add,Kernel.pair,← mul_sum,R.one,mul_one]

theorem right (q : Letters A) (D : Kernel (↥S → A) Y)
    (L : Kernel ((↥S → A) × Y) I) (R : Kernel ((↥S → A) × Y) J) (y : Y) (b : J) :
    Random.right (outcome q (triple D L R)) y b = outcome q (add D R) (y,b) := by
  unfold Random.right outcome
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  simp only [triple,add,Kernel.pair,← mul_sum,← sum_mul,L.one,one_mul]

theorem first (q : Letters A) (D : Kernel (↥S → A) Y)
    (L : Kernel ((↥S → A) × Y) I) (R : Kernel ((↥S → A) × Y) J) (y : Y) :
    Cross.base (outcome q (triple D L R)) Prod.fst y = outcome q D y := by
  rw [Cross.base_prod,Fintype.sum_prod_type]
  change ∑ a, Random.left (outcome q (triple D L R)) y a = _
  simp_rw [left]
  unfold outcome
  rw [sum_comm]
  simp only [add,← mul_sum,L.one,mul_one]

theorem inside (q : Letters A) (D : Kernel (↥S → A) Y)
    (L : Kernel ((↥S → A) × Y) I) (R : Kernel ((↥S → A) × Y) J) :
    Push (outcome q (triple D L R)) (outcome q (add D L)) (fun y => (y.1,y.2.1)) := by
  intro f
  simp only [Fintype.sum_prod_type,← sum_mul]
  exact sum_congr rfl fun y _ => sum_congr rfl fun a _ =>
    congrArg (· * f (y,a)) (left q D L R y a)

theorem earlier (q : Letters A) (D : Kernel (↥S → A) Y)
    (L : Kernel ((↥S → A) × Y) I) (R : Kernel ((↥S → A) × Y) J) :
    Push (outcome q (triple D L R)) (outcome q (add D R)) (fun y => (y.1,y.2.2)) := by
  intro f
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [← sum_mul]
  exact congrArg (· * f (y,b)) (right q D L R y b)

theorem base (q : Letters A) (D : Kernel (↥S → A) Y)
    (L : Kernel ((↥S → A) × Y) I) (R : Kernel ((↥S → A) × Y) J) :
    Push (outcome q (triple D L R)) (outcome q D) Prod.fst := by
  intro f
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  simp only [← sum_mul]
  rw [← Cross.base_prod,first]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Toll
end
