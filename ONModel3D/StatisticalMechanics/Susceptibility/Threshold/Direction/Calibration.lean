module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Frame
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Convergence

/-! Exterior normalization in the same frames as the determinant test.
The two magnetic windows may have mesh-dependent support and their
centering constants need no bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction

open Filter PhaseDiagram Synchronous
open Determinant (Frame Sample)
open scoped Topology

/-- The normalized remote covariance as a linear functional of the local reading. -/
def functional (D : Frame) (β : ℝ) : Reading →ₗ[ℝ] ℝ where
  toFun := D.ell β
  map_add' _ _ := by
    simp only [Frame.ell, cov, add_mul, map_add]
    ring
  map_smul' _ _ := by
    simp only [Frame.ell, cov, smul_mul_assoc, map_smul, smul_eq_mul, RingHom.id_apply]
    ring

theorem functional_apply (D : Frame) (β : ℝ) (V : Reading) :
    functional D β V = D.ell β V := rfl

theorem functional_one (D : Frame) (β : ℝ) : functional D β 1 = 0 := by
  simp [functional_apply, Frame.ell, cov, E_one]

/-- A finite probability average of dipoles with a change of units and centering. -/
def reference (D : Frame) (S : Sample) (d b : ℝ) : Reading :=
  d • (∑ j, S.w j • D.W (S.p j).1 (S.p j).2) - b • (1 : Reading)

theorem response (D : Frame) (β : ℝ) (S : Sample) (d b : ℝ) :
    D.ell β (reference D S d b) = ∑ j, d * S.w j * D.l β (S.p j).1 (S.p j).2 := by
  rw [← functional_apply]
  simp only [reference, map_sub, map_smul, map_sum, functional_one, smul_eq_mul, mul_zero,
    sub_zero, Finset.mul_sum, mul_assoc]
  rfl

/-- The denominator is measured on the actual reference window. -/
def Calibrated (β : ℝ) (D : ℕ → Frame) : Prop :=
  ∃ (S : ℕ → Sample) (d b : ℕ → ℝ) (K : Set (Point × Point)) (C : ℝ),
    IsCompact K ∧ (∀ p ∈ K, p.1 ≠ p.2) ∧
    ∀ᶠ i in atTop, (∀ j, (S i).p j ∈ K) ∧ |d i| ≤ C ∧ 0 < (D i).H ∧
      (D i).H = cov (XY.freeState β) (reference (D i) (S i) (d i) (b i)) (D i).Y

theorem Calibrated.window {β : ℝ} {D : ℕ → Frame} {l : Pair} (hc : Calibrated β D)
    (hl : PairLimit (fun i => (D i).l β) l) : Window l := by
  obtain ⟨S,d,b,K,C,hK,hsep,h⟩ := hc
  let ι := Σ i, (S i).J
  let embed (i : ℕ) : (S i).J ↪ ι :=
    Function.Embedding.sigmaMk (β := fun k => (S k).J) i
  refine ⟨ι,K,fun i => (D i).l β,fun i => Finset.univ.map (embed i),
    fun _ k => (S k.1).p k.2,fun i k => d i * (S k.1).w k.2,C,hsep,hl.uniform hK hsep,?_,?_,?_⟩
  · filter_upwards [h] with i hi k hk
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hk
    exact hi.1 j
  · filter_upwards [h] with i hi
    rw [Finset.sum_map]
    change ∑ j, |d i * (S i).w j| ≤ C
    simpa only [abs_mul,abs_of_nonneg ((S i).nonneg _), ← Finset.mul_sum, (S i).mass,
      mul_one] using hi.2.1
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [h] with i hi
    rw [Finset.sum_map]
    change 1 = ∑ j, d i * (S i).w j * (D i).l β ((S i).p j).1 ((S i).p j).2
    rw [← response (D i) β (S i) (d i) (b i), Frame.ell, ← hi.2.2.2,
      div_self hi.2.2.1.ne']

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction
end
