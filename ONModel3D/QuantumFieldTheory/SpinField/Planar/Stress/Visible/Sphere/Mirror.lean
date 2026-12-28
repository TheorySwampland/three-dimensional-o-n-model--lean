module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Sphere.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Magnetic

/-! The endpoint sends inversion in the physical sphere to reflection
through the plane at time ρ/2. The radial Gram identity follows
from the scalar primary transformation law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Sphere

open Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Insertion.Radial
open scoped Topology InnerProductSpace ContDiff

open Stress.Geometry

variable {ρ Δ p : ℝ} {K : Kernel 2} {G : ScalarStressKernel 2 (Fin 2)}
    {c : Part} {a : Word} {m : ℕ}

open ScalarStressKernel

def place (ρ : ℝ) (x : Point 2) : Point 2 := ρ • x + (ρ / 2) • axisTime

theorem planeMirror_place (ρ : ℝ) (x : Point 2) :
    planeMirror ρ (place ρ x) =
      place ρ ((QFTInfra.CFT.reflection axisTime).mulVec x) := by
  have he : (QFTInfra.CFT.reflection axisTime).mulVec axisTime = -axisTime := by
    change (Stress.reflection axisTime).mulVec axisTime = -axisTime
    rw [reflection_apply, ← radius_sq, radius_axisTime]
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring
  rw [planeMirror, place, place, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, he]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  ring

theorem planeMirror_motion (hρ : 0 < ρ) (a : Word) (i : Fin a.length) :
    planeMirror ρ (motion ρ 1 a i) = place ρ (chart (a.outer i)) := by
  rw [motion_one hρ, Word.outer, Function.comp_apply, chart_mirror (a.nonzero i) (a.inside i)]
  exact planeMirror_place ρ _

theorem joint_motion (hρ : 0 < ρ) (a b : Word) :
    Fin.append (planeMirror ρ ∘ (push hρ a).point) (push hρ b).point =
      place ρ ∘ chart ∘ Fin.append a.outer b.point := by
  change Fin.append (planeMirror ρ ∘ motion ρ 1 a) (motion ρ 1 b) = _
  funext i
  cases i using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right,
    Function.comp_apply, planeMirror_motion hρ]
  exact motion_one hρ b _

theorem spin_place (hc : G.IsConformal (fun _ => Δ)) (hρ : 0 < ρ)
    (l : Fin m → Fin 2) {x : Config 2 m} (hx : Function.Injective x) :
    spin G m l (place ρ ∘ x) = ρ ^ (-(m : ℝ) * Δ) * spin G m l x := by
  simpa only [Matrix.one_mulVec, Function.comp_def, place] using
    (conformal_spin hc m l x hx).1 1 ((ρ / 2) • axisTime) ρ (by simp) hρ

theorem chart_joint (hc : G.IsConformal (fun _ => Δ)) (a b : Word) :
    spin G (a.length + b.length) (Fin.append a.label b.label)
      (chart ∘ Fin.append a.outer b.point) = a.poleScale Δ * b.poleScale Δ * pairing G Δ a b := by
  rw [chart_spin hc _ (a.joint_distinct b) (a.shift_off_pole b), pairing, Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, a.poleScale_outer Δ]
  unfold Word.poleScale
  ring

theorem planePair_push (hc : (magneticExtension K).IsConformal (fun _ => Δ)) (hρ : 0 < ρ)
    (a b : Word) :
    planePair K ρ (push hρ a) (push hρ b) =
      ρ ^ (-((a.length + b.length : ℕ) : ℝ) * Δ) *
        (a.poleScale Δ * b.poleScale Δ * pairing (magneticExtension K) Δ a b) := by
  have he (m : ℕ) (l : Fin m → Fin 2) : K m l = spin (magneticExtension K) m l :=
    (magneticExtension_spin K m l).symm
  rw [planePair, joint_motion hρ]
  erw [he (a.length+b.length) (Fin.append a.label b.label)]
  change spin (magneticExtension K) (a.length + b.length) (Fin.append a.label b.label) _ = _
  rw [spin_place hc hρ _ (chart_injective.comp (a.joint_distinct b)), chart_joint hc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Sphere
end
