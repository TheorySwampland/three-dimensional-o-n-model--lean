module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Fold.Reflect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Push
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Transfer.Inner

/-!
# Resampling separated blocks inside a mirror pairing
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Fold

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Fold
open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal

open Displacement.Odd

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s m : ℕ}
    {X Y : Observable}

open Stress.Fixed.Construction.Displacement.Posterior (Local)
open QFTInfra.LatticeMaximalCorrelation (shift axisReflection)
open StatisticalMechanics (move mem_move)

variable {u v : Site} {t l : ℕ} {Z : Observable}

theorem update_left (hν : Row β ν) (hd : 16*(t:ℝ) < dist u v)
    (hu : u ∈ box l) (hs : t+l < s)
    (hX : Local t X) (hY : Local t Y) (hZ : Local (t+l) Z) :
    (∫ ω, (shift u X * shift v Y) ω * turn s Z ω ∂ν.toMeasure) =
      ∫ ω, (shift u (Report.wall β t X) * shift v Y) ω * turn s Z ω ∂ν.toMeasure := by
  have he : DependsOn (shift v Y * turn s Z) {w | w-u ∉ box (t-1)} := by
    intro σ τ h
    exact congrArg₂ (· * ·) (shifted_remote hd hY h) (turn_remote hu hs hZ h)
  have hh := integral_wall_mul hν u hX.bounded
    ((hY.bounded.translate v).mul (hZ.bounded.reindex _)) he
  simp only [Pi.mul_apply, mul_assoc]
  exact hh

theorem update_both (hν : Row β ν) (ht : 0 < t)
    (hd : 16*(t:ℝ) < dist u v)
    (hu : u ∈ box l) (hv : v ∈ box l) (hs : t+l < s)
    (hX : Local t X) (hY : Local t Y) (hZ : Local (t+l) Z) :
    (∫ ω, (shift u X * shift v Y) ω * turn s Z ω ∂ν.toMeasure) =
      ∫ ω, (shift u (Report.wall β t X) * shift v
          (Report.wall β t Y)) ω * turn s Z ω ∂ν.toMeasure := by
  rw [update_left hν hd hu hs hX hY hZ,
    mul_comm (shift u (Report.wall β t X)) (shift v Y),
    update_left hν (by rw [dist_comm]; exact hd) hv hs hY
        ((Detect.Displacement.Posterior.Local.wall hX) ht) hZ,
    mul_comm (shift v (Report.wall β t Y))]

theorem pairing_skew (hν : Row β ν)
    (hX : IsBoundedObservable X) (hZ : IsBoundedObservable Z) (hz : flip Z = -Z) (s : ℕ) :
    (∫ ω, skew X ω * turn s Z ω ∂ν.toMeasure) =
      2 * ∫ ω, X ω * turn s Z ω ∂ν.toMeasure := by
  have ht : IsBoundedObservable (turn s Z) := hZ.reindex _
  have hf : IsBoundedObservable (flip X) := hX.reindex _
  have he := Detect.integral_flip hν 0 0 (hf.mul ht).1
  have eq : QFTInfra.Lattice.MaximalCorrelation.axisReflection 0 0 = M :=
    (Odd.Parity.axial_point 0).symm
  rw [eq] at he
  have hh (ω : SpinConfiguration 2) : turn s Z (ω ∘ M) = -turn s Z ω := by
    have hw : turn s Z (ω ∘ M) = flip Z (ω ∘ axisReflection 2 (2*s)) :=
      congrArg Z (funext fun x => congrArg ω (commute s x).symm)
    rw [hw, hz]
    rfl
  have hm (ω : SpinConfiguration 2) : flip X (ω ∘ M) = X ω := congrFun (flip_flip X) ω
  simp_rw [hm, hh, mul_neg, integral_neg] at he
  simp only [skew, Pi.sub_apply, sub_mul]
  rw [integral_sub ((hX.mul ht).integrable _) ((hf.mul ht).integrable _), ← he]
  ring

theorem mirror_update (hν : Row β ν) (ht : 0 < t)
    (hd : 16*(t:ℝ) < dist u v)
    (hu : u ∈ box l) (hv : v ∈ box l) (hs : t+l < s)
    (hX : Local t X) (hY : Local t Y) :
    mirror ν (skew (shift u X * shift v Y)) s ≤
      mirror ν (skew (shift u (Report.wall β t X) * shift v (Report.wall β t Y))) s := by
  let P := shift u X * shift v Y
  let W := shift u (Report.wall β t X) * shift v (Report.wall β t Y)
  let Z := skew P
  have hp : Local (t+l) P := (hX.translate hu).mul (hY.translate hv)
  have hw : Local (t+l) W := (((Detect.Displacement.Posterior.Local.wall hX) ht).translate hu).mul
      (((Detect.Displacement.Posterior.Local.wall hY) ht).translate hv)
  have hz : Local (t+l) Z := local_skew hp
  have h₁ := local_box hz ν
  have h₂ := local_box (local_skew hw) ν
  have ho : flip Z = -Z := flip_skew P
  have he : (∫ ω, Z ω * turn s Z ω ∂ν.toMeasure) =
      ∫ ω, skew W ω * turn s Z ω ∂ν.toMeasure := by
    rw [pairing_skew hν hp.bounded hz.bounded ho s,
      pairing_skew hν hw.bounded hz.bounded ho s]
    exact congrArg ((2:ℝ) * ·) (update_both hν ht hd hu hv hs hX hY hz)
  change mirror ν Z s ≤ mirror ν (skew W) s
  rcases (mirror_nonneg ν Z s).eq_or_lt with h | h
  · exact h.ge.trans (mirror_nonneg ..)
  apply le_of_mul_le_mul_right _ h
  rw [← sq, Detect.mirror_sq hν h₁.measurable h₁.memLp h₁.dependsOn hs.le]
  exact he.trans_le (Detect.mirror_pair_le hν h₂.measurable h₂.memLp h₂.dependsOn
    h₁.measurable h₁.memLp h₁.dependsOn hs.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Fold
end
