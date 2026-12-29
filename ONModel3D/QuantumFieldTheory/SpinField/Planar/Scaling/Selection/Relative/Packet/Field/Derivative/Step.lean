module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Sensor.Step

/-! A direction replaces one private letter law by its signed masses.
The other sites retain their independent probabilities at the fixed reader. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

open Reference MeasureTheory UniqueCFT.Report QFTInfra.Foundation Stress
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A : Type} [Fintype A] {m : ℕ}

def Variation (V : Field 2 → A → ℝ) (ω : Field 2) : ℝ := ∑ b, |V ω b|

def signed (U W : Reader A) (ω : Field 2) (b : A) := (U.law ω).mass b - (W.law ω).mass b

theorem variation_nonneg (V : Field 2 → A → ℝ) (ω : Field 2) : 0 ≤ Variation V ω :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem variation_smul (t : ℝ) (V : Field 2 → A → ℝ) (ω : Field 2) :
    Variation (t • V) ω = |t| * Variation V ω := by
  simp only [Variation,Pi.smul_apply,smul_eq_mul,abs_mul,Finset.mul_sum]

def child (Δ : ℝ) (m : ℕ) (ω : Field 2) (d : Site) :=
  (Sensor.D Δ m ω).comp (Reference.translate d)

def G (Δ : ℝ) (K : Channel (width m) A) (W : Reader A) : Module.End ℝ (Field 2 → A → ℝ) where
  toFun V ω b := ∑ i : ↥K.cell, ∑ x : ↥K.cell → A,
    ((∏ j ∈ Finset.univ.erase i, (W.law (child Δ m ω j.val)).mass (x j)) *
      V (child Δ m ω i.val) (x i)) * (K.rule x).mass b
  map_add' V T := by
    funext ω b
    simp only [Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib]
  map_smul' t V := by
    funext ω b
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring

theorem child_measurable (Δ : ℝ) (m : ℕ) (d : Site) :
    Measurable fun ω => child Δ m ω d :=
  ((Reference.translate d).precomp ℝ).continuous.measurable.comp (Sensor.measurable Δ m)

theorem G_measurable (Δ : ℝ) (K : Channel (width m) A) (W : Reader A)
    (V : Field 2 → A → ℝ) (hV : ∀ b, Measurable (fun ω => V ω b)) (a : A) :
    Measurable fun ω => (G Δ K W V) ω a := by
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun x _ =>
    Measurable.mul (Measurable.mul ?_ ((hV (x i)).comp (child_measurable Δ m i.val)))
      measurable_const
  exact Finset.measurable_prod _ fun j _ => (W.measurable (x j)).comp (child_measurable Δ m j.val)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
end
