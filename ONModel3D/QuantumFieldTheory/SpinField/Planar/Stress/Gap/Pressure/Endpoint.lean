module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Even
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Joint
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount

/-!
# The two shell readings

Take the pressure radius to be four times the report radius. The
report annulus then has exactly the prescribed hole and outer volume.
The same four weights work for every bounded intervening reading.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure

open Critical NonGaussian MeasureTheory Construction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {s : ℕ} {C : ℝ}
    {X Y F G H : Observable}

def localLaw (s : ℕ) := Report.freeLaw (annulus 128 s)

theorem volume_eq (s : ℕ) : volume (4*s) = annulus 128 s := by
  rw [volume, annulus, show 128*(4*s) = 4*128*s by omega, show 4*s/8 = s/2 by omega]

theorem middle_window (s : ℕ) : middle (4*s) ⊆ Report.window 128 s :=
  Finset.sdiff_subset_sdiff (Cut.box_subset (by omega)) (Cut.box_subset (by omega))

theorem shell_inner (s : ℕ) : shell s ⊆ inner (4*s) := by
  refine Finset.subset_inter (Finset.sdiff_subset.trans (Cut.box_subset (by omega))) ?_
  exact Finset.sdiff_subset_sdiff (Cut.box_subset (by omega)) (Cut.box_subset (by omega))

theorem shell_outer (s : ℕ) : shell (128*s) = outer (4*s) := by
  rw [shell, outer, show 2*(128*s) = 64*(4*s) by omega, show 128*s = 32*(4*s) by omega]

structure Near (s : ℕ) (X F : Observable) (C : ℝ) : Prop where
  bounded : IsBoundedObservable F
  support : DependsOn F (shell s : Set Site)
  bound : ∀ σ, |F σ| ≤ C
  transfer : ∀ H, IsBoundedObservable H → DependsOn H (Report.window 128 s : Set Site) →
    (∫ σ, X σ * H σ ∂(freeCube (128*s)).toMeasure) =
      ∫ σ, F σ * H σ ∂(localLaw s).toMeasure

structure Far (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : ℕ)
    (Y G : Observable) (C : ℝ) : Prop where
  bounded : IsBoundedObservable G
  support : DependsOn G (shell (128*s) : Set Site)
  bound : ∀ σ, |G σ| ≤ C
  transfer : ∀ H, IsBoundedObservable H → DependsOn H (box (2*(128*s)) : Set Site) →
    (∫ σ, H σ * Y σ ∂ν.toMeasure) =
      ∫ σ, H σ * G σ ∂(freeCube (128*s)).toMeasure

structure Frame (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : ℕ)
    (X Y : Observable) (C : ℝ) where
  f : Observable
  g : Observable
  d : Observable
  ρ : Observable
  inner : Near s X f C
  outer : Far ν s Y g C
  hole : Near s 1 d C
  restore : Far ν s 1 ρ C
  even : IsEven f
  nonneg : ∀ σ, 0 ≤ ρ σ
  bounded : IsBoundedObservable X
  supported : DependsOn X (box (2*(128*s)) : Set Site)

theorem Near.joint (hF : Near s X F C) (hG : Far ν s Y G C)
    (hX : IsBoundedObservable X) (hx : DependsOn X (box (2*(128*s)) : Set Site))
    (hH : IsBoundedObservable H) (hh : DependsOn H (Report.window 128 s : Set Site)) :
    pairing ν (X * Y) H = pairing (localLaw s) (F * G) H := by
  have hs := hh.mono (Finset.coe_subset.mpr (Report.window_box 128 s))
  have hg := hG.support.mono (Finset.coe_subset.mpr (Report.shell_window (by decide : 1 ≤ 128) s))
  have he := hG.transfer _ (hX.mul hH) (fun _ _ e => congrArg₂ (· * ·) (hx e) (hs e))
  have hi := hF.transfer _ (hH.mul hG.bounded) (fun _ _ e => congrArg₂ (· * ·) (hh e) (hg e))
  simp only [pairing, Pi.mul_apply, mul_right_comm (X _) (Y _), mul_right_comm (F _) (G _),
    ← mul_assoc] at he hi ⊢
  exact he.trans hi

theorem Frame.single (h : Frame ν s X Y C) (hH : IsBoundedObservable H)
    (hh : DependsOn H (Report.window 128 s : Set Site)) :
    pairing ν X H = pairing (localLaw s) (h.f * h.ρ) H := by
  simpa only [mul_one] using h.inner.joint h.restore h.bounded h.supported hH hh

theorem Frame.pair (h : Frame ν s X Y C) (hH : IsBoundedObservable H)
    (hh : DependsOn H (Report.window 128 s : Set Site)) :
    pairing ν (X * Y) H = pairing (localLaw s) (h.f * h.g) H :=
  h.inner.joint h.outer h.bounded h.supported hH hh

theorem Frame.total (h : Frame ν s X Y C) (hH : IsBoundedObservable H)
    (hh : DependsOn H (Report.window 128 s : Set Site)) :
    (∫ σ, H σ ∂ν.toMeasure) = pairing (localLaw s) (h.d * h.ρ) H := by
  simpa only [pairing, Pi.one_apply, one_mul] using h.hole.joint h.restore
    (.of_continuous continuous_const) (fun _ _ _ => rfl) hH hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure
end
