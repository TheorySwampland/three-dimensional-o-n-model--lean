module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Variation
import MaximalCorrelation.Axis
import MaximalCorrelation.ReflectedDifference

/-! Face-diagonal lattice reflections in a time and space coordinate,
including arbitrary measurable real tests supported on finite patches. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation
  (Normal IsReflectionPositiveState IsLocalL2 diagonalReflection translate)
open Stress.Fixed.Gap.Report (Test)

abbrev height (i : Fin 2) (s : ℤ) (x : Site) : ℤ := x 0 + s*x i.succ

abbrev step (i : Fin 2) (s : ℤ) : Site := Critical.diagonalStep 0 i.succ s

abbrev reflectSite (i : Fin 2) (s q : ℤ) : Site → Site := diagonalReflection 0 i.succ s q

abbrev reflect (i : Fin 2) (s q : ℤ) (σ : SpinConfiguration 2) : SpinConfiguration 2 :=
  σ ∘ reflectSite i s q

private abbrev normal (i : Fin 2) {s : ℤ} (hs : s = 1 ∨ s = -1) : Normal :=
  Normal.diag 0 i.succ (Fin.succ_ne_zero i).symm s hs

private theorem mirror_eq (i : Fin 2) {s : ℤ} (hs : s = 1 ∨ s = -1) (q : ℤ) :
    (normal i hs).mirror q = reflectSite i s q :=
  Normal.diag_mirror _ _ _ _ hs q

theorem height_add (i : Fin 2) (s : ℤ) (x y : Site) :
    height i s (x+y) = height i s x + height i s y :=
  map_add (Normal.diagHeight 0 i.succ s) x y

theorem height_zsmul_step (i : Fin 2) {s : ℤ} (hs : s = 1 ∨ s = -1) (m : ℤ) :
    height i s (m • step i s) = 2*m :=
  (normal i hs).ht_zsmul_v m

theorem height_reflectSite (i : Fin 2) {s : ℤ} (hs : s = 1 ∨ s = -1) (q : ℤ) (x : Site) :
    height i s (reflectSite i s q x) = 2*q-height i s x := by
  rw [← mirror_eq i hs q]
  exact (normal i hs).ht_mirror q x

theorem reflectSite_comp (i : Fin 2) {s : ℤ} (hs : s = 1 ∨ s = -1) (q p : ℤ) (x : Site) :
    reflectSite i s q (reflectSite i s p x) = (q-p) • step i s + x := by
  rw [← mirror_eq i hs q, ← mirror_eq i hs p]
  exact (normal i hs).mirror_comp q p x

theorem reflectSite_add (i : Fin 2) {s : ℤ} (hs : s = 1 ∨ s = -1) (q : ℤ) (a x : Site) :
    reflectSite i s q (a+x) = reflectSite i s 0 a + reflectSite i s q x := by
  let n := normal i hs
  change reflectSite i s q (a+x) = _
  rw [← mirror_eq i hs q, ← mirror_eq i hs 0]
  change n.mirror q (a+x) = n.mirror 0 a + n.mirror q x
  simp only [Normal.mirror, map_add, zero_sub, sub_add_eq_sub_sub, sub_smul, neg_smul]
  abel

theorem reflect_comp (i : Fin 2) {s : ℤ} (hs : s = 1 ∨ s = -1) (q p : ℤ)
    (σ : SpinConfiguration 2) :
    reflect i s p (reflect i s q σ) = translate ((q-p) • step i s) σ := by
  funext x
  exact congrArg σ (reflectSite_comp i hs q p x)

theorem reflect_translate (i : Fin 2) {s : ℤ} (hs : s = 1 ∨ s = -1) (q : ℤ)
    (a : Site) (σ : SpinConfiguration 2) :
    reflect i s q (translate a σ) = translate (reflectSite i s 0 a) (reflect i s q σ) := by
  funext x
  change σ (a + reflectSite i s q x) =
    σ (reflectSite i s q (reflectSite i s 0 a + x))
  rw [reflectSite_add i hs q, reflectSite_comp i hs 0 0, sub_self, zero_smul, zero_add]

theorem reflect_preserving {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hr : IsReflectionPositiveState ν.toMeasure) (i : Fin 2)
    {s : ℤ} (hs : s = 1 ∨ s = -1) (q : ℤ) :
    MeasurePreserving (reflect i s q) ν.toMeasure ν.toMeasure := by
  have h := (normal i hs).mirror_preserving hr q
  rw [mirror_eq i hs q] at h
  exact h

theorem diagonal_positive {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hr : IsReflectionPositiveState ν.toMeasure) (i : Fin 2)
    {s : ℤ} (hs : s = 1 ∨ s = -1) (q : ℤ) {A : Set Site}
    (hA : A.Finite) (hside : A ⊆ {x | q ≤ height i s x})
    {F : SpinConfiguration 2 → ℝ} {K : ℝ} (hF : Test F K) (hdep : DependsOn F A) :
    0 ≤ ∫ σ, F σ * F (reflect i s q σ) ∂ν.toMeasure :=
  hr.diagonal 0 i.succ (Fin.succ_ne_zero i).symm s hs q A hA hside F
    ⟨hF.1,MemLp.of_bound hF.1.aestronglyMeasurable K
      (.of_forall fun σ => (Real.norm_eq_abs _).trans_le (hF.2 σ)),hdep⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone
end
