module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Small

/-! Convert local input estimates at each marked point to the two
unprojected Palm wall bounds on the initial cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {r : ℕ} {a D q M : ℝ}

/-- Three estimates before truncation. The complete side is refreshed
with the original independent field of heights. -/
def InsertionBound (ν : Grid.Law) (r : ℕ) (d : ℝ) : Prop :=
  ∀ (p : Part) (ω : Sample) (k : Label), N.anchor ω k = 0 →
    N.HeightBudget W ν r (!k.1) ω k d ∧
    Integrable (fun η => N.splitCost W ν p r (replaceHeight (!k.1) ω η) k)
      Height.law.toMeasure ∧
    (∫ η, N.splitCost W ν p r (replaceHeight (!k.1) ω η) k ∂Height.law.toMeasure) ≤ d ∧
    N.HeightChange W ν p r ω k d

theorem wallSmall_of_insertion (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (he : Function.Even W.value) (hr : 6 * N.reach ≤ r) (hr' : 0 < r)
    (hm : 1 ≤ M) (hmax : ∀ b, N.depth b ≤ 4 * M)
    (ha : 0 ≤ a) (hD : 0 ≤ D) (hq : 0 ≤ q)
    (hh : N.InsertionBound W ν r (D * M ^ q * Real.exp (-(a * M)))) :
    N.WallSmall W ν r (a / 2) (gainPrice N.k W D) (q + 4) M := by
  have hM := zero_le_one.trans hm
  have hd : 0 ≤ D * M ^ q * Real.exp (-(a * M)) := by positivity
  intro p b
  refine N.wall_average W hν hc (by omega) hr' he p b
    (N.preserving_replaceHeight b (!b)) ?_
  intro ω i hi
  obtain ⟨hb, hs, hu, hv⟩ := hh p ω (b,i) hi
  exact (N.signed_height W hν hc p hr hi hd hb hs hu hv
    (Real.exp_pos (a / 2 * M))).trans
      (gain_bound N.k W hm ha hD hq (zero_le_one.trans (N.depth_one b)) (hmax b))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
