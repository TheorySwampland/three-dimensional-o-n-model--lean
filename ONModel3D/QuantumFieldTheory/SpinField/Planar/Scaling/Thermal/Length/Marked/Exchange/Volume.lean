module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Exchange.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Exchange.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Free
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Passage

/-! All labels are read in one and the same free volume. Only the
finite six-point term and the actual finite subtraction are taken
to their limiting values. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Exchange

open Filter NonGaussian Bridge Bridge.Sector Bridge.Arm
open StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open scoped Topology

variable {β : ℝ} (hb : 0 ≤ β) {Λ : Finset Site}

def finiteExcess (Λ : Finset Site) (x x' u v y : Site) : ℝ :=
  mixed (freeLaw β Λ) x x' u v y / 4 -
    freeResponse hb Λ v u * (fourPoint (freeLaw β Λ) x x' y y / 2)

theorem finiteExcess_le (x x' u v y : ↥Λ) :
    finiteExcess hb Λ x.val x'.val u.val v.val y.val ≤
      Visit.see (freeGraph hb Λ) 1 x x' u v (fun r => 1 - r y) := by
  have h := finite (freeGraph hb Λ) x x' u v y zero_le_one le_rfl
  rw [finiteExcess, freeResponse, dite_eq_left ⟨v.property,u.property⟩]
  rw [six, Arrival.four, residual_one, residual_one] at h
  simp only [XY.Current.monomial_mul, XY.Current.monomial_single, pow_one] at h
  have he : evaluation x' * evaluation x * evaluation v /
      (evaluation y * evaluation y * evaluation u) =
      evaluation x * evaluation x' / evaluation y ^ 2 * (evaluation v / evaluation u) := by
    rw [div_mul_div_comm, sq, mul_comm (evaluation x')]
  rw [he, freeGraph_fourier, ← readCharge_moment, map_mul, map_div, map_mul, map_pow,
    map_div, relabel_evaluation, relabel_evaluation, relabel_evaluation,
    relabel_evaluation, relabel_evaluation, mul_comm (evaluation x'), freeGraph_fourPoint] at h
  exact h

theorem tendsto_finiteExcess (x x' u v y : Site) :
    Tendsto (fun N => finiteExcess hb (box N) x x' u v y) atTop
      (𝓝 (excess (freeState β) x x' u v y)) := by
  have hh := ((continuous_readCharge (evaluation x * evaluation x' / evaluation y ^ 2 *
    (evaluation v / evaluation u))).tendsto _).comp (tendsto_freeLaw hb eventually_subset_box)
  have ht := tendsto_freeResponse hb eventually_subset_box v u
  rw [← neg_sub v u, spinTwoPoint_neg (freeState_stationary hb)] at ht
  exact (hh.div_const 4).sub (ht.mul ((tendsto_fourPoint hb eventually_subset_box
    x x' y y).div_const 2))

theorem placed (x : Site) : ∀ᶠ N in atTop, (Arrival.place N 0 x).val = x := by
  filter_upwards [eventually_subset_box {x}] with N h
  have hx : 0 + x ∈ box N := by rw [zero_add]; exact h (Finset.mem_singleton_self _)
  rw [Arrival.place,dite_eq_left hx]
  exact zero_add _

theorem volume (x x' u v y : Site) :
    ∀ᶠ N in atTop, finiteExcess hb (box N) x x' u v y ≤
      Visit.see (freeGraph hb (box N)) 1 (Arrival.place N 0 x) (Arrival.place N 0 x')
        (Arrival.place N 0 u) (Arrival.place N 0 v) (fun r => 1 - r (Arrival.place N 0 y)) := by
  filter_upwards [placed x,placed x',placed u,placed v,placed y] with N hx hx' hu hv hy
  have he := finiteExcess_le hb (Arrival.place N 0 x) (Arrival.place N 0 x')
    (Arrival.place N 0 u) (Arrival.place N 0 v) (Arrival.place N 0 y)
  rwa [hx,hx',hu,hv,hy] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Exchange
end
