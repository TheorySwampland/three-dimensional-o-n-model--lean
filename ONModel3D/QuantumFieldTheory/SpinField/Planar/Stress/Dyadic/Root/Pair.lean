module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Adjacent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Array
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Window

/-! Insert the projected change into the two adjacent probes. All
geometric, intensity, parity and moment factors are explicit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open NonGaussian Displacement

namespace Nets

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {r : ℕ}
    {h : ℕ → ℝ} {A γ c C a D q : ℝ} {n m : ℕ}

/-- Comparison on a fixed pair of scales with the two heat estimates
left as inputs. The first-moment cost and the projection price are
uniform in the polarization. -/
theorem projected_pair (hν : IsFreeBoundaryState betaChi ν) (p : Part)
    (hs : N.Scheduled h A n m) (hA : 0 ≤ A)
    (hr : 0 < r) (hr' : 2*N.reach ≤ r) (hD : 0 ≤ D)
    (hp : ReverseAt ν r γ c C) (hw : Heat.Weights γ c C a D q (Mesh.depth A (h m)))
    (X Y : Observable)
    (hy : Cutoff ν r (Y - N.commonProbe W ν p true) (N.intensity true) a D q (Mesh.depth A (h m)))
    (hx : Cutoff ν r (X - N.commonProbe W ν p false) (N.intensity false) a D q (Mesh.depth A (h m)))
    (hz : ∀ b, PalmEstimate (N.palmLaw b).toMeasure ν r (N.changes W ν p b) a D q
      (Mesh.depth A (h m))) :
    ∃ (E : Observable) (V : Site → Observable),
      Rerooted ν r (Y - X) E V
        ((projectionFactor * coefficient N.k D) * (Mesh.length h m)⁻¹ ^ 3 *
          Real.exp (-(Heat.rate γ c a * Mesh.depth A (h m) ^ γ))) ∧
      RootMoments ν r V
        ((projectionFactor * coefficient N.k D) * (Mesh.length h m)⁻¹ ^ 3 *
          Mesh.depth A (h m) ^ q) := by
  obtain ⟨hc,hh⟩ := N.pair_bound W p hs.coarse hs.fine hs.adjacent hr (hs.one hA)
    hD hν hp hw hy hx hz
  have hraw := N.raw_difference W (fun b => (hz b).plan)
    (fun b => N.changes_bound W hν hs.comparable p b hr' (hs.depth_upper hA))
  have hproj := hraw.project hν p
  let E := (Y - N.commonProbe W ν p true) - (X - N.commonProbe W ν p false)
  have ht : Y - X = E + shiftSum r (projectArray p (N.difference W ν p)) := by
    rw [← N.commonProbe_sub W hν p (by omega : N.reach ≤ r)
      (fun b => (hz b).plan.finite) hraw.bounded]
    unfold E
    abel
  refine ⟨E,_,⟨ht,hy.localize.sub hx.localize,hproj.localize,?_⟩,hproj.moments hr ?_⟩
  · rw [mul_assoc projectionFactor, mul_assoc projectionFactor]
    apply hraw.prediction
    rw [N.total_difference W (fun b => (hz b).plan)]
    exact hc
  · rw [mul_assoc projectionFactor, mul_assoc projectionFactor, mul_left_comm (3 : ℝ)]
    exact (mul_le_mul_of_nonneg_right (projectCost_le p)
      (mul_nonneg (by norm_num) hraw.nonneg)).trans
      (mul_le_mul_of_nonneg_left hh projectionFactor_pos.le)

end Nets

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
