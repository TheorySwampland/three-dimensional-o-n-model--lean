module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Window.Riemann

/-! A common integrable bound on the continuum cells obtained by replacing each inverse
distance by twice the corresponding inverse distance between cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration

open Filter MeasureTheory
open Selector
open Selector.Circle
open scoped Classical Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

open Finset
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Tensor (corner point)
open scoped ENNReal

variable {D g R n : ℕ} {z : Fin n → Fat.Cell} {σ : Equiv.Perm (Fin n)}

/-- The Cartesian product of the closed cells carrying the marks. -/
def rooms (g : ℕ) (z : Fin n → Fat.Cell) : Set (Fin n → Space) :=
  Set.univ.pi (fun v => Fat.room g (z v))

theorem mem_rooms {p : Fin n → Space} : p ∈ rooms g z ↔ ∀ v, p v ∈ Fat.room g (z v) :=
  Set.mem_univ_pi

theorem measurableSet_rooms (g : ℕ) (z : Fin n → Fat.Cell) : MeasurableSet (rooms g z) :=
  MeasurableSet.univ_pi fun _ => Fat.measurableSet_room _ _

theorem volume_rooms (g : ℕ) (z : Fin n → Fat.Cell) :
    volume (rooms g z) = ENNReal.ofReal ((Fat.side g ^ 3) ^ n) := by
  have hs := Fat.side_pos g
  rw [rooms, volume_pi_pi]
  simp only [Fat.volume_room, prod_const, card_univ, Fintype.card_fin, ENNReal.ofReal_pow (show 0 ≤ Fat.side g ^ 3 by positivity)]

theorem integrable_rooms (g : ℕ) (z : Fin n → Fat.Cell) (A : ℝ) :
    Integrable ((rooms g z).indicator fun _ => A) volume :=
  (integrable_indicator_iff (measurableSet_rooms _ _)).mpr
    (integrableOn_const (by rw [volume_rooms]; exact ENNReal.ofReal_ne_top))

/-- The constant density after using the distances between the cells. -/
def cellCap (H : ℕ → ℝ) (g : ℕ) (z : Fin n → Fat.Cell) (σ : Equiv.Perm (Fin n)) : ℝ :=
  H n * ∏ v, (2 * Fat.near g (z v) (z (σ v)))

theorem cellCap_nonneg {H : ℕ → ℝ} (hH : 0 < H n) (g : ℕ) (z : Fin n → Fat.Cell)
    (σ : Equiv.Perm (Fin n)) : 0 ≤ cellCap H g z σ :=
  mul_nonneg hH.le (prod_nonneg fun _ _ => mul_nonneg zero_le_two (Fat.near_nonneg _ _ _))

theorem integral_rooms (H : ℕ → ℝ) (g : ℕ) (z : Fin n → Fat.Cell) (σ : Equiv.Perm (Fin n)) :
    ∫ p, (rooms g z).indicator (fun _ => cellCap H g z σ) p =
      H n * 2 ^ n * ∏ v, (Fat.side g ^ 3 * Fat.near g (z v) (z (σ v))) := by
  have hs := Fat.side_pos g
  rw [integral_indicator_const _ (measurableSet_rooms _ _), Measure.real, volume_rooms,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul, cellCap]
  simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  ring

theorem closed_room (g : ℕ) (x : Fat.Cell) : IsClosed (Fat.room g x) := by
  let C (k : Fin 3) := Set.Icc (Fat.side g * x k) (Fat.side g * x k + Fat.side g)
  have he : Fat.room g x = ⋂ k, (fun u : Space => u k) ⁻¹' C k := by
    ext y
    simp only [Set.mem_iInter, Set.mem_preimage]
    rfl
  rw [he]
  exact isClosed_iInter fun _ => isClosed_Icc.preimage (by fun_prop)

theorem bump_vanish {p : Space} {x : Fat.Cell} (hp : p ∉ Fat.room g x) :
    ∀ᶠ R : ℕ in atTop, Fat.bump g x (point R (corner R p)) = 0 := by
  have ht : Tendsto (fun R : ℕ => point R (corner R p)) atTop (𝓝 p) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ (tendsto_const_div_atTop_nhds_zero_nat 2))
    filter_upwards [eventually_gt_atTop 0] with R hR using Tensor.norm_corner_le hR p
  exact (ht.eventually ((closed_room g x).isOpen_compl.mem_nhds hp)).mono fun R hR =>
    Classical.byContradiction fun hn => hR (Fat.bump_room hn)

theorem inside_rooms (h : Threshold.BoundaryState β ν) {H : ℕ → ℝ}
    (hH : PointBound h i j (6 * D + 1) H) (hz : Fat.Apart z) (hD : ∀ v, z v ∈ Fat.cube D g)
    (hσ : ∀ v, σ v ≠ v) {p : Fin n → Space} (hp : p ∈ rooms g z) (ha : Circle.Apart p) :
    ∀ᶠ R in atTop, density h i j R (corners R p) σ ≤ cellCap H g z σ := by
  have h1 := mem_rooms.mp hp
  have h2 (k l) : ‖p k - p l‖ ≤ 6 * D + 1 :=
    (norm_sub_le _ _).trans (by linarith [Fat.room_norm (hD k) (h1 k), Fat.room_norm (hD l) (h1 l)])
  filter_upwards [(hH n).2 p ha h2 σ hσ] with R hR
  refine hR.trans (mul_le_mul_of_nonneg_left (prod_le_prod₀
    (fun _ _ => inv_nonneg.mpr (norm_nonneg _)) fun v _ => ?_) (hH n).1.le)
  exact Fat.room_dist (hz v _ (hσ v).symm) (h1 v) (h1 _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration
end
