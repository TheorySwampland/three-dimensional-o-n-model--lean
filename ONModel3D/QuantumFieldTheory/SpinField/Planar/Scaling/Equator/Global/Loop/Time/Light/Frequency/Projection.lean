module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Energy.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Section
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Regular
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Complement
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Regular

/-! # Pointwise limits of transfer filters in the Hilbert ultraproduct -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency

open Filter
open scoped Topology InnerProductSpace

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]

/-- The limiting filter weights the regular projection and its orthogonal complement
by the two limiting values of the probe. -/
def part (D : Ultra.Flow E) (V : Ultrafilter ι) (odd : Bool) (x : Ultra.Space V E) :
    Ultra.Space V E :=
  (if odd then (0 : ℂ) else 1) • (D.regular V).starProjection x +
    last odd • (x - (D.regular V).starProjection x)

theorem part_false (D : Ultra.Flow E) (V : Ultrafilter ι) (x : Ultra.Space V E) :
    part D V false x = (D.regular V).starProjection x := by
  simp [part, last]

theorem part_true (D : Ultra.Flow E) (V : Ultrafilter ι) (x : Ultra.Space V E) :
    part D V true x = (mass : ℂ) • (x - (D.regular V).starProjection x) := by
  simp [part, last]

theorem filter_limit [∀ i, FiniteDimensional ℂ (E i)] (A : ∀ i, E i →L[ℂ] E i)
    (hp : ∀ i, (A i).IsPositive) (hn : ∀ i, ‖A i‖ ≤ 1)
    {r : ι → ℝ} (hr : ∀ i, 0 < r i) {V : Ultrafilter ι} (hr' : Tendsto r V atTop)
    (odd : Bool) {n : ι → ℕ} (hnInf : Tendsto n V atTop) (x : Ultra.Space V E) :
    Tendsto (fun κ : ℝ => Ultra.operator V (filters A hp hn r odd κ) x) (𝓝[>] 0)
      (𝓝 (part (Energy.motion A hp hn hr) V odd x)) := by
  let D := Energy.motion A hp hn hr
  let y := (D.regular V).starProjection x
  let z := x - y
  have hy : y ∈ D.regular V := Submodule.starProjection_apply_mem _ _
  have hz : z ∈ (D.regular V)ᗮ := Submodule.sub_starProjection_mem_orthogonal _
  have hyLim := on_regular A hp hn hr hr' odd hy
  have hzLim : Tendsto (fun κ : ℝ => Ultra.operator V (filters A hp hn r odd κ) z)
      (𝓝[>] 0) (𝓝 (last odd • z)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with κ hκ
    exact (on_complement A hp hn hr hr' odd hκ hnInf hz).symm
  change Tendsto (fun κ : ℝ => Ultra.operator V (filters A hp hn r odd κ) x) (𝓝[>] 0)
    (𝓝 ((if odd then (0 : ℂ) else 1) • y + last odd • z))
  have hsplit : y + z = x := by
    change y + (x - y) = x
    rw [add_comm, sub_add_cancel]
  refine (hyLim.add hzLim).congr fun κ => ?_
  change Ultra.operator V (filters A hp hn r odd κ) y +
    Ultra.operator V (filters A hp hn r odd κ) z = _
  rw [← map_add, hsplit]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency
end
