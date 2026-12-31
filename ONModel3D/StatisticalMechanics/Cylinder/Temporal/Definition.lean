module

public import ONModel3D.StatisticalMechanics.Cylinder.Reading.Measurable
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Fourier
public import ONModel3D.StatisticalMechanics.Cylinder.Affinity.Kernel

/-! The two-layer linear reading before adjusting the direction of the
first layer. The zero mode records a difference in magnetic units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Temporal

open Filter MeasureTheory
open Shape (Box Frequency fundamental residue phase reading widths volume)
open Mehler (Label)
open Reading (Pair Full)
open scoped ComplexConjugate Topology InnerProductSpace
variable {N L : ℕ+} {S : Finset Label} {r R M : ℕ} [NeZero M] {β ρ m A δ t : ℝ}

def raw (S : Finset Label) (m A : ℝ) (p : Layer N L × Layer N L) : Full N S :=
  ((Real.sqrt L.val/m) • (Direction.layerMean p.2 - Direction.layerMean p.1),
    fun k => (Reading.mode A k.val p.1,Reading.mode A k.val p.2))

theorem continuous_raw (N L : ℕ+) (S : Finset Label) (m A : ℝ) :
    Continuous (raw (N := N) (L := L) S m A) :=
  by
    unfold raw
    refine Continuous.prodMk ?_ (continuous_pi fun k => ?_)
    · have h : Continuous (fun p : Layer N L × Layer N L =>
          Direction.layerMean p.2 - Direction.layerMean p.1) :=
        (Direction.continuous_mean.comp continuous_snd).sub
          (Direction.continuous_mean.comp continuous_fst)
      exact (continuous_const (y := Real.sqrt L.val/m)).smul h
    exact ((Reading.continuous_mode N L A k.val).comp continuous_fst).prodMk
      ((Reading.continuous_mode N L A k.val).comp continuous_snd)

def record (S : Finset Label) (m A : ℝ) (r : ℕ) (σ : Box L M → Spin N) : Full N S :=
  raw S m A (Periodic.read (Affinity.half L r) σ)

theorem continuous_record (N L : ℕ+) (S : Finset Label) (m A : ℝ) (r M : ℕ) [NeZero M] :
    Continuous (record (N := N) (L := L) (M := M) S m A r) :=
  (continuous_raw N L S m A).comp (Periodic.continuous_read N L (M * L.val) _)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Temporal
end
