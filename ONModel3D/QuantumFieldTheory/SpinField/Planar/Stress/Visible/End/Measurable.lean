module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Triple
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window.Atom
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner

/-! Measurability in the moving center uses only the parameter
integral. When the exterior family is inverted the formula is needed
on its actual domain of good tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology InnerProductSpace ContDiff

variable {ι κ : Type} [Fintype ι] [Fintype κ] {μ : FieldLaw 2}
    {K : Kernel 2} {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}

open Insertion.Radial (Space state)

variable {n : ℕ} {X : Type} [MeasurableSpace X] {u : X → Point 2}

theorem moving_window (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (l : Fin n → Fin 2) (f : X → Fin n → RealTest)
    (hf : ∀ i, Measurable (fun p : X × Point 2 => f p.1 i p.2)) :
    StronglyMeasurable (fun x => window (magneticExtension K) Δ l (f x)) := by
  have h : Measurable (fun p : X × Config 2 n => ∏ i, f p.1 i (p.2 i)) :=
    Finset.measurable_fun_prod _ fun i _ =>
      (hf i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  exact (h.stronglyMeasurable.smul
    ((Shear.Net.Window.state_measurable hc l).comp_measurable measurable_snd)).integral_prod_right'

private theorem moving_test (Δ : ℝ) (r : Spacing) (f : RealTest) (hu : Measurable u) :
    Measurable (fun p : X × Point 2 => placeTest Δ r (u p.1) f p.2) := by
  simp only [placeTest_apply]
  exact measurable_const.mul (f.continuous.measurable.comp
    ((Dilation.space r).symm.continuous.measurable.comp
      (measurable_snd.sub (hu.comp measurable_fst))))

theorem moving_join (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (a b : Block) (r : Spacing) (hu : Measurable u) :
    StronglyMeasurable (fun x =>
      Block.vector (magneticExtension K) Δ ((a.place Δ r (u x)).join b)) := by
  refine moving_window hc (Fin.append a.l b.l)
    (fun x => Fin.append (placeTest Δ r (u x) ∘ a.f) b.f) ?_
  intro i
  cases i using Fin.addCases with
  | left i =>
    simp only [Fin.append_left, Function.comp_apply]
    exact moving_test Δ r _ hu
  | right i =>
    simp only [Fin.append_right]
    exact (b.f i).continuous.measurable.comp measurable_snd

theorem moving_invert (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (a : Block) (r : Spacing) (hu : Measurable u)
    (hg : ∀ x, (a.place Δ r (u x)).good) :
    StronglyMeasurable (fun x =>
      Block.vector (magneticExtension K) Δ ((a.place Δ r (u x)).invert Δ)) := by
  refine moving_window hc a.l (fun x => kelvin Δ ∘ (placeTest Δ r (u x) ∘ a.f)) ?_
  intro i
  have hi : Measurable (UniqueCFT.Kelvin.inv : Point 2 → Point 2) := by
    unfold UniqueCFT.Kelvin.inv
    exact ((Geometry.continuous_radius.measurable.pow_const (2:ℕ)).inv).smul measurable_id
  have he (x : X) (z : Point 2) :
      kelvin Δ (placeTest Δ r (u x) (a.f i)) z =
        radius z ^ (2*Δ-6) * placeTest Δ r (u x) (a.f i) (UniqueCFT.Kelvin.inv z) :=
    kelvin_acts Δ _ (hg x i) _
  simp only [Function.comp_apply, he]
  exact ((Geometry.continuous_radius.measurable.comp measurable_snd).pow_const _).mul
    ((moving_test Δ r (a.f i) hu).comp (measurable_fst.prodMk (hi.comp measurable_snd)))

namespace Table

theorem moving_pair (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (A : Table ι) (B : Table κ) (r : Spacing) (hu : Measurable u) :
    StronglyMeasurable (fun x => vector (magneticExtension K) Δ
      ((A.approx Δ r (u x)).join B)) := by
  exact Finset.stronglyMeasurable_fun_sum (f := fun i : ι × κ => fun x =>
    (r.val ^ (-3 : ℝ) * A.coeff i.1 * B.coeff i.2) •
      Block.vector (magneticExtension K) Δ
        (((A.term i.1).place Δ r (u x)).join (B.term i.2))) _
    (fun i _ => (moving_join hc (A.term i.1) (B.term i.2) r hu).const_smul
      (r.val ^ (-3 : ℝ) * A.coeff i.1 * B.coeff i.2))

theorem moving_exterior (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (A : Table ι) (r : Spacing) (hu : Measurable u)
    (hg : ∀ x, (A.place Δ r (u x)).good) :
    StronglyMeasurable (fun x => vector (magneticExtension K) Δ
      ((A.place Δ r (u x)).invert Δ)) := by
  exact Finset.stronglyMeasurable_fun_sum (f := fun i : ι => fun x =>
    A.coeff i • Block.vector (magneticExtension K) Δ
      (((A.term i).place Δ r (u x)).invert Δ)) _
    (fun i _ => (moving_invert hc (A.term i) r hu (fun x => hg x i)).const_smul (A.coeff i))

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window
end
