module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Overlap.Observe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Overlap.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Overlap.Moment

/-! The one-step image of a translated cylinder test is represented
by its field mean and a centered score on the root letter alone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

open Reference MeasureTheory Meet.Reading
open UniqueCFT.Report (Law)
open Finset
open scoped Classical


open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Meet Stress Critical Recovery.Smooth.Exterior StatisticalMechanics
open Overlap
open Meet.Restart.Layer (translate)
open Planar.Recovery.Strong.Magnetic (info)

variable {A : Type} [Fintype A] {r n : ℕ} {J : Channel (width r) A}

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {q : Letters A} {μ : FieldLaw 2} {W : Reader A} {a u Δ : ℝ}


theorem overlap (J : Channel (width r) A) (hj : J.push q = q)
    (hc : Mixing.Interior J) (hh : Homogeneous q)
    (hμ : ConformalLaw μ Δ) (hw : Realizes μ Δ J q W a)
    (hi : ∀ j ∈ J.cell, ‖j‖ + 1/2 ≤ (width r:ℝ)*a)
    (hn : 0 < a ∧ a + 2*((n:ℝ)+1)/(width r:ℝ) < u ∧ u < 1/2)
    (f : (↥(box n) → A) → ℝ) (i : ↥(box r)) :
    ∃ V : Field 2 → A → ℝ,
      (∀ b, Measurable[information (core u)] (fun ω => V ω b)) ∧
      (∀ ω, ∑ b, V ω b = 0) ∧
      (∀ ω, Variation V ω ≤ 2*mean W n (fun x => |f x|) (child Δ r ω i.val)) ∧
      Report μ W (Orbit.step hj (translate hh i.val ((Hilbert.tests q).expand (box n) f)))
        (fun ω => mean W n f (child Δ r ω i.val)) V := by
  let V (ω : Field 2) := center J (fine W Δ r ω) i.val f
  refine ⟨V,field_measurable hw hi hn i f,fun ω => center_zero ..,?_,?_⟩
  · intro ω
    rw [mean_eq]
    exact center_bound ..
  intro S hs x
  let T := J.support S ∪ region J n i.val
  have ht : region J n i.val ⊆ T := subset_union_right
  have hj' : J.support S ⊆ T := subset_union_left
  rw [observed hj hh hμ hw S x i.val f ht hj']
  refine integral_congr_ae ?_
  filter_upwards [hw.translated hμ] with ω hω
  have hr (j : Site) (b : A) :
      (chances J (fine W Δ r ω) j).mass b = (W.sensor.read ω j).mass b := by
    rw [hω j,Sensor.step_read]
    rfl
  refine (local_joint hc hj' hi hn i ht (fine W Δ r ω) hs x f).trans ?_
  rw [mean_eq,probability,inserted,
    ← mul_prod_erase _ _ (mem_univ (⟨0,hs⟩ : ↥S))]
  simp only [V,center,hr]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
end
