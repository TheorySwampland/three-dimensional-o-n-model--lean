module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace.Product

/-! Resample all mutually disjoint strict interiors before estimating the error. The other factors remain exterior at every step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Gap.Report (Test)
open WallGate.Door (predict)
open StatisticalMechanics (move)
open Meet.Marker (word mix rest)
open Finset
open scoped Classical

local notation "Ω" => SpinConfiguration 2
variable {μ : ProbabilityMeasure Ω} {x : Site} {n r : ℕ}
    {H X Y : Observable} {C D K η : ℝ}

variable {I : Type} {s a : Finset I} {i : I} {f g : I → Observable}

variable {z : I → Site} {l : I → ℕ}


def tile (z : I → Site) (l : I → ℕ) (i : I) :=
  StatisticalMechanics.move (z i) (box (l i))

def localize (z : I → Site) (f : I → Observable) (i : I) : Observable :=
  relocate (z i) (f i)

def projected (z : I → Site) (l : I → ℕ) (f : I → Observable) (i : I) : Observable :=
  relocate (z i) (predict (l i) (f i))

structure Factors (l : I → ℕ) (f : I → Observable) : Prop where
  bounded : ∀ i, IsBoundedObservable (f i)
  supported : ∀ i, DependsOn (f i) (box (l i) : Set Site)

theorem Factors.local_bounded (h : Factors l f) (z : I → Site) (i : I) :
    IsBoundedObservable (localize z f i) :=
  (h.bounded i).translate _

theorem Factors.project (h : Factors l f) (hl : ∀ i, 0 < l i) :
    Factors l (fun i => predict (l i) (f i)) :=
  ⟨fun i => (h.bounded i).gibbsAverage _,fun i =>
    (wall_dependsOn (hl i) (h.bounded i).1 (h.supported i)).mono
      (Finset.coe_subset.mpr Finset.sdiff_subset)⟩

theorem Factors.external (h : Factors l f)
    (he : ∀ i j, i ≠ j → Disjoint (tile z l i) (tile z l j)) {i j : I} (hne : j ≠ i) :
    DependsOn (localize z f j) (tile z l i : Set Site)ᶜ := by
  refine (shift_dependsOn (h.supported j) (z j)).mono ?_
  exact fun _ hj hi => disjoint_left.mp (he j i hne) hj hi

structure Ready (μ : ProbabilityMeasure Ω) (z : I → Site) (l : I → ℕ) (H : Observable) : Prop where
  positive : ∀ i, 0 < l i
  separate : ∀ i j, i ≠ j → Disjoint (tile z l i) (tile z l j)
  localLaw : ∀ i, Fixes μ (StatisticalMechanics.move (z i) (box (l i-1)))
  bounded : IsBoundedObservable H
  outside : ∀ i, DependsOn H (tile z l i : Set Site)ᶜ

theorem Ready.project (h : Ready μ z l H) (hf : Factors l f) (s : Finset I) :
    (∫ σ, word s (localize z f) σ * H σ ∂μ.toMeasure) =
      ∫ σ, word s (projected z l f) σ * H σ ∂μ.toMeasure := by
  have hp := hf.project h.positive
  have he := telescope μ s (localize z f) (projected z l f) H (η := 0)
  refine sub_eq_zero.mp (abs_nonpos_iff.mp ((he ?_).trans_eq (mul_zero _)))
  intro a _ i _ _
  have hd : DependsOn (rest s a i (localize z f) (projected z l f))
      (tile z l i : Set Site)ᶜ :=
    rest_local (fun _ _ hne => hf.external h.separate hne)
      (fun _ _ hne => hp.external h.separate hne)
  have hb := (rest_bounded (s := s) (a := a) (i := i)
    (hf.local_bounded z) (hp.local_bounded z)).mul h.bounded
  exact abs_nonpos_iff.mpr (sub_eq_zero.mpr ((h.localLaw i).at_site (hf.bounded i) hb
    (fun _ _ hστ => congrArg₂ (· * ·) (hd hστ) (h.outside i hστ))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace
end
