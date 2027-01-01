module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Projection

/-! Restriction commutes with taking the difference inside the posterior. A scalar
reading can therefore be bounded using the same test as the reverse update. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Truncate

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Green (discount discount_pos)
open Meet.Reading (positive)
open Recovery.Letter.Restart.Symmetry (Group3)
open Jet (Fields Laws Solvers input point)
open Word.Arm (Sampling)
open Real (exp)
open scoped Classical Topology
open Update.Ring (Step)
open Recovery.Letter (Word)
open WordJet (Direction)
open PowerSeries (coeff)
open Jet (layers)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
open Meet.Taylor (table kernel)
open Recovery.Layer.Band.Tree (combine le_combine)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Posterior (crop)

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {N m n k : ℕ}
    {K : Channel (width m) A} {κ r₀ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y : Fields X q} {F : Laws A X S} {w₀ : Solvers q S X}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η ε : ℝ}

variable (b : Jet.Series l R β hc hκ hq hh D hN hs u w₀ r₀ Y F)
    (hr : Update.Ring.Physical ν η)
    (ht : ∀ᶠ s in l, ∀ i < 2*R s, Step ν hc (q s i) (q s (i+1)) η)


variable {s i M : ℕ} {x : X} {g : Word A n → Direction} {f v : Word A M → Direction}

omit [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem next_difference (hn : n ≤ M) :
    nextTest hc (positive (hq s i) hκ) (fun j => layers hκ (hq s) (Y s x) j i) f -
      Posterior.reverse hκ hq hc Y F s x i hn g =
      Posterior.reverse hκ hq hc Y F s x i (le_refl M) (f - crop hn g) := by
  let y := point hκ (hq s) (Y s x) (F s x) i
  rw [nextTest,Posterior.reverse,Posterior.reverse,← reverse_projection hc _ y hn,
    ← reverse_projection hc _ y (le_refl M)]
  funext z
  simp only [Pi.sub_apply,reverseStep,WordJet.Shield.average,Function.comp_apply,
    mul_sub,sum_sub_distrib,sub_mul,crop]
  rfl

omit [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem read_difference {r a : ℕ} {B H : ℝ} (hp : 0 < r) (hB : 1 ≤ B)
    (h : ∀ j < k, Reverse.Cost (q s i) r a B (F s x j i)) (hM : M ≤ S s)
    (he : Posterior.Envelope (q s i) k r H (f-v)) :
    |coeff k (panel_read hκ hq F s x i hM f) - coeff k (panel_read hκ hq F s x i hM v)| ≤
      ((k:ℝ)+1)*(B*(1+M)^a*H) := by
  have hh := read_envelope (positive (hq s i) hκ) hp hB h hM he
  simpa only [panel_read,weighted,crop,Pi.sub_apply,Function.comp_apply,
    mul_sub,sum_sub_distrib,map_sub] using hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Truncate
end
