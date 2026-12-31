module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Correct
import Mathlib.Tactic.Linarith

/-! Calibrate the actual finite rules point by point before taking the
limit. No symmetry of the position-dependent finite correction is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Filter Finset Reference Carrier MeasureTheory
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Meet.Terminal (rule)
open UniqueCFT.Report (Law)
open Precision.Activity (size)
open Calibration (Adjustment Children Equivariant)
open scoped Classical Topology

variable {A E : Type} [Fintype A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m r M : ℕ} {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A}
    {hc : Meet.Mixing.Interior K} {δ D : ℝ} {R : Adjustment A E m r}
    {ι : Type} {l : Filter ι} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hs : R.Safe hc δ) (hd : 0 ≤ D) (ht : D ≤ δ) (p : Law A)

def correction (x : Children A E m) (hx : ∀ y, size (x y) ≤ D) (w : Word A m) : Law A where
  mass a := (rule hc 0 w).mass a + R.change p x w a
  positive a := by
    apply (half_pos ((rule hc 0 w).positive a)).trans_le
    have hb := Calibration.Adjustment.small (p := p) hs hd ht x hx w a
    linarith only [(abs_le.mp hb).1]
  total := by rw [sum_add_distrib,(rule hc 0 w).total,R.change_zero,add_zero]

namespace Family

variable (f : Family ι A ν m)
    (x : ι → ℕ → Site → Children A E m) (hx : ∀ j i z y, size (x j i z y) ≤ D)

def adjusted : Family ι A ν m :=
  {f with rows := fun j => {f.rows j with
    rule := fun i z => correction hs hd ht p (x j i z) (hx j i z)}}

theorem adjusted_expands (h : f.Expands l) : (f.adjusted hs hd ht p x hx).Expands l :=
  ⟨h.base,h.layers⟩

theorem adjusted_turns (h : f.Turns l β) : (f.adjusted hs hd ht p x hx).Turns l β := by
  intro g S
  filter_upwards [h g S] with j hj
  obtain ⟨u,hu,hc⟩ := hj
  exact ⟨u,⟨hu.weight,hu.sensor⟩,hc⟩

theorem calibrated [Nonempty A]
    (ho : Tier.Respects β K) (hk : Spin.Central m r (rule hc))
    (d : ℕ → Children A E m) (he : ∀ i, Equivariant β (R.change p (d i)))
    (hb : ∀ i y, size (d i y) ≤ D * (((width m:ℝ)^M)⁻¹)^i)
    (hl : ∀ i z y (L : (A → E) →L[ℝ] ℝ),
      Tendsto (fun j => L (x j i z y)) l (𝓝 (L (d i y)))) :
    (f.adjusted hs hd ht p x hx).Calibrated l
      (Calibration.Adjustment.correct hs hd ht ho hk d he hb).build :=
  Calibration.Adjustment.calibrated hs hd ht ho hk d he hb x
    (fun j => (f.adjusted hs hd ht p x hx).rows j |>.rule)
    (fun _ _ _ _ => Eventually.of_forall fun _ => rfl) hl

end Family

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
