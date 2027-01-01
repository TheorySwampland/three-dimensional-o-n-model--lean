module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Tame

/-! Bound all terms with at least two direction factors uniformly for unit interpolation parameters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb

open Finset Reference
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update.Power (Pair Form extract extract_sum recover update update_form)
open Actual.Jet (curve)
open scoped Classical

open Filter MeasureTheory NonGaussian
open Actual.Jet (Tame Panel)
open Actual.Update.Ring (Step)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Polynomial (multiply nonlinear)

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] {l : Filter ℕ} {R S : ℕ → ℕ}
    {p q : ℕ → ℕ → Letters A} {U V : ℕ → Panel A X S}
    {m N : ℕ} {K : Channel (width m) A} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {η : ℝ} {hc : Meet.Mixing.Interior K}

theorem square_tame (hr : Update.Ring.Physical ν η)
    (ht : ∀ᶠ s in l, ∀ i < 2*R s, Step ν hc (p s i) (q s i) η)
    (hp : ∀ s i L x, 0 < entries (p s i) L x) (hq : ∀ s i L x, 0 < entries (q s i) L x)
    {W Z : Panel A X S} (hw : Tame l R p q W) (hz : Tame l R p q Z) (D : ℕ) :
    Tame l R q p (fun s (x : X × ℝ) i => square hc (hp s i) (hq s i) (S s) D
      (W s x.1 i) (Z s x.1 i) x.2) := by
  let L (d : ℕ) (a : ℝ) : Panel A X S := fun s x i =>
    nonlinear hc (hp s i) (hq s i) (S s) d (W s x i + a • Z s x i)
  have hL (d : ℕ) (a : ℝ) : Tame l R q p (L d a) :=
    (hw.add (hz.scale a)).operation hr ht hp hq (Nat.succ_pos d)
  let F (d j : ℕ) : Panel A X S := fun s x i => extract (d+2) j (fun a => L d a s x i)
  have hf (d j) : Tame l R q p (F d j) := Tame.coefficient (hL d) (d+2) j
  refine Tame.sum (J := range D) (U := fun d s (x : X × ℝ) i =>
    remainder (d+2) (nonlinear hc (hp s i) (hq s i) (S s) d)
      (W s x.1 i) (Z s x.1 i) x.2) (fun d _ => ?_)
  exact Tame.sum (J := range (d+2+1) \ range 2)
    (U := fun j s (x : X × ℝ) i => x.2^(j-2) • F d j s x.1 i)
    (fun j _ => multiply (hf d j) _)

omit [Nonempty A] in
theorem pull {Y : Type} [NormedAddCommGroup Y] {W : Panel A X S} (hw : Tame l R p q W)
    (f : Y → X) (hf : ∀ y, ‖y‖ ≤ 1 → ‖f y‖ ≤ 1) :
    Tame l R p q (fun s y i => W s (f y) i) := by
  obtain ⟨k,a,hk,h⟩ := hw
  refine ⟨k,a,hk,fun K hK => ?_⟩
  obtain ⟨c,hc,h⟩ := h K hK
  refine ⟨c,hc,fun γ hγ => ?_⟩
  obtain ⟨C,hC,ht⟩ := h γ hγ
  exact ⟨C,hC,ht.mono fun _ h y hy => h (f y) (hf _ hy)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb
end
