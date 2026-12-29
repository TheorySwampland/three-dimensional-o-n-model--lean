module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Slab
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Position
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Window
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Magnetic.Definition
import Mathlib.Tactic.FinCases

/-! A time-zero projection preserves the spatial support of a slab sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open Critical Filter MeasureTheory StatisticalMechanics Set UniqueCFT.Entropy
open Critical.Rotation (Plane)
open Scaling.Equator.Loop.Time
open Scaling.Equator.Plane (place)
open Recovery (location)
open Recovery.Strong.Magnetic (info evaluate local_lattice)
open scoped ContDiff

/-- Drop the time index of a lattice site. -/
def planeSite (i : Site) : Sweep.Site := ![i 1,i 2]

def planeComplex (x : Plane) : ℂ := ⟨x 0,x 1⟩

theorem pin_place (i : Site) : Trace.pin true i = place (planeSite i) := by
  funext j
  fin_cases j <;> rfl

theorem samplePoint_planeSite {t : ℕ → ℝ} {a : ℕ → Spacing}
    (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹) (n : ℕ) (i : Site) :
    Light.Plane.samplePoint t n (planeSite i) =
      planeComplex (Reading.event (location (a n) i)).2 := by
  rw [Light.Plane.samplePoint,Real.exp_neg,← he,Reading.event_apply]
  apply Complex.ext
  · rw [Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact congrArg ((a n).val * ·) (Sweep.embed_re (planeSite i))
  · rw [Complex.real_smul,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    exact congrArg ((a n).val * ·) (Sweep.embed_im (planeSite i))

theorem slab_sample_inRect {a : ℕ → Spacing} {t : ℕ → ℝ} {V : Ultrafilter Light.Index}
    {D : Set ℂ} {d e : ℂ} {P : Set Plane} {S : LatticeFamily}
    (hS : IsRawField S) (z : Spacing → Spacing)
    (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹) (hD : Light.Plane.rectangle d e ⊆ D)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hP : tsupport ψ ⊆ P) (hs : planeComplex '' P ⊆ Light.Plane.rectangle d e) (m : ℕ) :
    ∃ A : ℕ → Finset Sweep.Site, Light.Plane.InRect V t D (fun n _ => A n) ∧
      ∀ n, DependsOn (Trace.sample S z (a n) (Margin.slabTest m hψ hc) true)
        (place '' (A n : Set Sweep.Site)) := by
  classical
  let F := Margin.slabTest m hψ hc
  have hF : HasCompactSupport ⇑F := Margin.slabTest_compact m hψ hc
  have hf (n : ℕ) : (location (a n) ⁻¹' tsupport ⇑F).Finite :=
    Current.Lattice.Identify.location_finite hF (a n)
  let A (n : ℕ) := (hf n).toFinset.image planeSite
  have hslab : tsupport ⇑F ⊆ Reading.event ⁻¹' (tsupport (Margin.slabTime m) ×ˢ tsupport ψ) :=
    (Reading.test_inside (Margin.slab_smooth m hψ) (Margin.slab_compact m hc)
      (Margin.slab_support m ψ)).2
  refine ⟨A,⟨d,e,hD,.of_forall fun p y hy => ?_⟩,?_⟩
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    rw [samplePoint_planeSite he]
    have hi' : location (a p.1) i ∈ tsupport ⇑F := (hf p.1).mem_toFinset.mp hi
    exact hs ⟨_,hP (hslab hi').2,rfl⟩
  have hcmp := Current.Lattice.Identify.component_support 0 F
  have htest := evaluate (hF.of_isClosed_subset (isClosed_tsupport _) hcmp) hcmp
  intro n σ τ hστ
  apply local_lattice hS z (a n) htest
  intro i hi
  change σ (Trace.pin true i) = τ (Trace.pin true i)
  rw [pin_place]
  exact hστ _ ⟨planeSite i,Finset.mem_image.mpr ⟨i,(hf n).mem_toFinset.mpr hi,rfl⟩,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
