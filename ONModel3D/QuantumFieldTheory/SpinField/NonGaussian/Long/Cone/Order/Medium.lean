module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Final
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Schur

/-! One finite graph with its radii, its places and its units. A window becomes a time mark, a terminal weight or a local leg after division by the corresponding unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open MeasureTheory
open Bridge Bridge.Chain
open Height.Wave (Space)
open State (Window)
open scoped ENNReal

/-- A weakened graph, the places of its sites and the units of volume, leg and time. -/
structure Medium where
  I : Type
  E : Type
  [sites : Fintype I]
  [same : DecidableEq I]
  [bonds : Fintype E]
  graph : Bridge.Graph I E
  q : I → ℝ
  nonneg : 0 ≤ q
  place : I → Space
  volume : ℝ
  unit : ℝ
  time : ℝ
  volume_pos : 0 < volume
  unit_pos : 0 < unit
  time_pos : 0 < time

attribute [instance] Medium.sites Medium.same Medium.bonds

namespace Medium
variable (M : Medium) {f h φ : Space → ℝ} {r s : M.I → ℝ} {u y : M.I}

/-- A window read as a terminal weight. -/
def raw (f : Space → ℝ) : M.I → ℝ≥0∞ := fun x => ENNReal.ofReal (f (M.place x))

/-- A window read as a clock. -/
def mark (φ : Space → ℝ) : M.I → ℝ≥0∞ :=
  fun x => ENNReal.ofReal (φ (M.place x) / (M.volume * M.time))

/-- A window read as a local leg. -/
def spot (κ : Space → ℝ) : M.I → ℝ≥0∞ :=
  fun x => ENNReal.ofReal (κ (M.place x) / (M.volume^2 * M.unit))

/-- The ordered reading of the marks l from the weight σ to the terminal window f. -/
def read (σ : M.I → ℝ≥0∞) (l : List (Space → ℝ)) (f : Space → ℝ) : ℝ≥0∞ :=
  load M.graph σ (l.map M.mark) (M.raw f) M.q

/-- The local ordinary leg of the window f at y. -/
def one (f : Space → ℝ) (r : M.I → ℝ) (y : M.I) : ℝ :=
  near M.graph r y (f ∘ M.place) / (M.volume * M.unit)

/-- The local mark at y between the windows f and h. -/
def two (f h : Space → ℝ) (r : M.I → ℝ) (y : M.I) : ℝ :=
  cross M.graph r y (f ∘ M.place) (h ∘ M.place) / (M.volume^2 * M.unit * M.time)

/-- The relative number of the sites in a set. -/
def size (A : Set M.I) : ℝ≥0∞ := ∑ y, A.indicator (fun _ => ENNReal.ofReal (1/M.volume)) y

theorem mark_eq (φ : Space → ℝ) (y : M.I) :
    M.mark φ y = ENNReal.ofReal (1/(M.volume*M.time)) * M.raw φ y := by
  rw [mark,raw,← ENNReal.ofReal_mul (by have := M.volume_pos; have := M.time_pos; positivity)]
  congr 1
  ring

theorem spot_eq (κ : Space → ℝ) (y : M.I) :
    M.spot κ y = ENNReal.ofReal (1/(M.volume^2*M.unit)) * M.raw κ y := by
  rw [spot,raw,← ENNReal.ofReal_mul (by have := M.volume_pos; have := M.unit_pos; positivity)]
  congr 1
  ring

/-- The path from u to f with a mark at y, in the unit of time. -/
def ahead (f : Space → ℝ) (r : M.I → ℝ) (u y : M.I) : ℝ :=
  cross M.graph r y (Pi.single u 1) (f ∘ M.place) / M.time

/-- The leg from u to y in the unit of volume. -/
def reach (r : M.I → ℝ) (u y : M.I) : ℝ := M.volume * response M.graph r u y

theorem cross_single (r : M.I → ℝ) (u y : M.I) (f : Space → ℝ) :
    cross M.graph r y (Pi.single u 1) (f ∘ M.place) =
      ∑ b, f (M.place b) * (pairResponse M.graph r u b y / 2) := by
  rw [cross,Finset.sum_eq_single_of_mem u (Finset.mem_univ u) fun z _ hz => by
    simp only [Pi.single_eq_of_ne hz,zero_mul,Finset.sum_const_zero],Finset.sum_div]
  exact Finset.sum_congr rfl fun b _ => by
    rw [Pi.single_eq_same,one_mul,Function.comp_apply,mul_div_assoc]

theorem mark_beat (hr : 0 ≤ r) (hf : ∀ x, 0 ≤ f x) (hφ : ∀ x, 0 ≤ φ x) (u y : M.I) :
    M.mark φ y * beat M.graph (M.raw f) u y r =
      ENNReal.ofReal (φ (M.place y) / M.volume * M.ahead f r u y) := by
  have hb : beat M.graph (M.raw f) u y r =
      ENNReal.ofReal (cross M.graph r y (Pi.single u 1) (f ∘ M.place)) := by
    rw [cross_single,ENNReal.ofReal_sum_of_nonneg fun b _ =>
      mul_nonneg (hf _) (div_nonneg (pairResponse_nonneg _ hr ..) zero_le_two)]
    exact Finset.sum_congr rfl fun b _ => (ENNReal.ofReal_mul (hf _)).symm
  rw [hb,mark,← ENNReal.ofReal_mul (div_nonneg (hφ _)
    (mul_nonneg M.volume_pos.le M.time_pos.le)),ahead]
  congr 1
  have := M.volume_pos.ne'
  have := M.time_pos.ne'
  field_simp

theorem raw_leg (φ : Space → ℝ) (u : M.I) (r : M.I → ℝ) :
    leg M.graph (M.raw φ) u r = ∑ y, ENNReal.ofReal (φ (M.place y) / M.volume * M.reach r u y) := by
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [raw,← ENNReal.ofReal_mul' (response_nonneg ..),reach]
  congr 1
  have := M.volume_pos.ne'
  field_simp

end Medium

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
