module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Atomic.Unit
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Atomic.Mesh

/-! The radial norm is the limit of the unnormalized exterior
prediction at the prescribed integer multiple of the original mesh. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Atomic

open Filter MeasureTheory QuantumFieldTheory.SpinField
open Critical Planar.Scaling Thermal
open NonGaussian (betaChi)
open Bond (State Observable width ball)
open Uniqueness (Realizes)
open Uniqueness.Rank.Radial.Wall
open Equator.Law (dimension)
open Equator.Rigid.Special (primaryLaws)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {u : ℕ → ℕ} {Y : ℕ → Observable} {p : Ultrafilter ℕ} {t : Spacing}
    {x : Read.space Q (dimension f Q)}

theorem norm (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ primaryLaws ν S f)
    (h : Realizes ν S f u Q) (hk : (p : Filter ℕ) ≤ atTop)
    (ht : 256 ≤ t.val) (ht' : ∃ n : ℕ, (n:ℝ) = t.val)
    (hobs : Observed ν hS f Q (dimension f Q) h.pos p t Y x)
    (hsup : ∀ᶠ i in p, DependsOn (Y i) (ball (2*(u i:ℝ)) : Set Site))
    (hfour : ∃ C : ℝ, ∀ᶠ i in p, (∫ σ, Y i σ ^ 4 ∂ν.toMeasure) ≤ C) :
    Tendsto (fun i => Projection.D ν (Y i) (width t.val (u i))) (p : Filter ℕ) (𝓝 ‖x‖) := by
  obtain ⟨n,hn⟩ := ht'
  have sc := (Equator.Rigid.Special.Radial.primary_dimension hν hS hf hQ).1
  obtain ⟨h',ho⟩ := enlarge hν hS hf h hk sc hn hobs
  have hl : ∀ᶠ i in p, DependsOn (Y i) (ball (((n*u i:ℕ):ℝ)/16) : Set Site) := by
    filter_upwards [hsup] with i hi
    refine hi.mono (Finset.coe_subset.mpr (Bond.ball_mono ?_))
    rw [Nat.cast_mul,hn]
    linarith only [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) (u i)),
      Nat.cast_nonneg (α := ℝ) (u i)]
  refine (unit_norm hν hS hf hQ h' hk ho hl hfour).congr fun i => ?_
  rw [width,one_mul,Nat.cast_mul,hn]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Atomic
