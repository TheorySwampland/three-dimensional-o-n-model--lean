module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Arrival.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Followed

/-! Normalization of the graph and the local input to the ordered
chain theorem. The chart is used only to evaluate test functions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Arrival

open MeasureTheory Filter NonGaussian Bridge Bridge.Chain
open Long.Cone
open Long.Cone.State (Window place potential green)
open Height.Wave (Space)
open scoped ENNReal Topology
open Long.Cone.Order (Medium Flat Shells Calm Whole clean final final_law)
open Threshold
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {v : ℕ} {S : Arrival}

/-- The medium of an arrival state at the scale 2^v. -/
@[reducible] def medium (hν : IsFreeBoundaryState betaChi ν) (v : ℕ) (S : Arrival) (hq : 0 ≤ S.q) : Medium where
  I := S.I
  E := S.E
  graph := S.graph
  q := S.q
  nonneg := hq
  place := fun x => place v S.o (S.loc x)
  volume := ((2:ℝ)^v)^3
  unit := axial ν (2^v)
  time := Qualification.amplitude ν (2^v)
  volume_pos := by positivity
  unit_pos := Harmonic.Pair.positive hν .magnetic _
  time_pos := Qualification.amplitude_pos hν _

/-- The active vertex divided by the row mass of the panel. -/
def active (v : ℕ) (S : Arrival) (x : S.I) : ℝ := if x = S.a then (S.row v)⁻¹ else 0

theorem active_nonneg (hr : 0 < S.row v) (x : S.I) : 0 ≤ active v S x := by
  unfold active
  split_ifs
  exacts [(inv_pos.mpr hr).le,le_rfl]

/-- The arrival states along a sequence of scales as media. -/
@[reducible] def media (hν : IsFreeBoundaryState betaChi ν) (v : ℕ → ℕ) (S : ℕ → Arrival)
    (hq : ∀ i, 0 ≤ (S i).q) (i : ℕ) : Medium := medium hν (v i) (S i) (hq i)

/-- The start weights at the active vertices. -/
def source (hν : IsFreeBoundaryState betaChi ν) (v : ℕ → ℕ) (S : ℕ → Arrival)
    (hq : ∀ i, 0 ≤ (S i).q) (i : ℕ) : (media hν v S hq i).I → ℝ≥0∞ :=
  fun x => ENNReal.ofReal (active (v i) (S i) x)

/-- The inputs at a sequence of arrival states: the local legs and marks have the limits of the
potential, the local bridges have mean time α around their ends, and the marked time is calm for the
local windows and for the active vertex. -/
structure Central (hν : IsFreeBoundaryState betaChi ν) (v : ℕ → ℕ) (S : ℕ → Arrival)
    (hq : ∀ i, 0 ≤ (S i).q) (𝒰 : Filter ℕ) (G : Space → ℝ) (C₀ α ρ : ℝ) : Prop where
  flat : Flat 𝒰 (media hν v S hq) G α ρ
  shells : Shells 𝒰 (media hν v S hq) G C₀ α 8 ρ
  middle : ∀ κ f, Window κ ρ → Window f ρ → Calm 𝒰 (media hν v S hq) ρ
    (fun i => (media hν v S hq i).spot κ) fun i => (media hν v S hq i).raw f
  ahead : ∀ f, Window f ρ → Calm 𝒰 (media hν v S hq) ρ (source hν v S hq)
    fun i => (media hν v S hq i).raw f
  behind : ∀ f, Window f ρ → Calm 𝒰 (media hν v S hq) ρ (fun i => (media hν v S hq i).raw f)
    (source hν v S hq)

/-- The inputs which are still to be supplied for all joint limits and arrival states with boxes
which are wide enough at every scale. -/
def SuppliedAt (hν : IsFreeBoundaryState betaChi ν) (M : ℕ) (p : ℝ) (r : Demand) (v : ℕ → ℕ) : Prop :=
  ∀ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ atTop →
  ∀ (S : ℕ → Arrival) (hS : ∀ i, (S i).Ready M (v i)), (∀ i, (S i).Wide r (v i)) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ i in (𝒰 : Filter ℕ), (S i).Small ν p (v i) ε) →
    ∃ α : ℝ, 0 < α ∧ Whole (clean (green ν v)) α ∧
      Full.Free ν v 𝒰 (potential α (green ν v)) α ∧
      ∃ C₀ ρ : ℝ, 8 < ρ ∧ ρ < 16 ∧
        Central hν v S (fun i => (hS i).nonneg) 𝒰 (clean (green ν v)) C₀ α ρ

def SuppliedOn (hν : IsFreeBoundaryState betaChi ν) (η : ℝ) (M : ℕ) (p : ℝ) (r : Demand) (P : ℕ → Prop) : Prop :=
  ∀ v : ℕ → ℕ, Harmonic.Limit.Joint ν η atTop v →
    (∀ᶠ i in atTop, P (v i)) → SuppliedAt hν M p r v


open Relative.Probe (frame_mem)

def onPanel (S : Arrival) (v : ℕ) (b : S.I) : ℝ≥0∞ := if b ∈ S.panel v then 1 else 0

variable {f φ : Space → ℝ} {R p : ℝ} {M : ℕ} {x : S.I}

theorem place_panel (hR : R < 16) (hx : ‖place v S.o (S.loc x)‖ ≤ R) : x ∈ S.panel v := by
  rw [mem_panel,frame_mem]
  intro j
  have hp : (0:ℝ) < 2^v := by positivity
  have hj : |(((S.loc x) j - S.o j : ℤ):ℝ)| < 16*2^v := by
    have h := (PiLp.norm_apply_le (place v S.o (S.loc x)) j).trans hx
    have he : place v S.o (S.loc x) j = (((S.loc x) j - S.o j : ℤ):ℝ)/(2:ℝ)^v := by
      rw [State.Arrival.place_flat]
      rfl
    rw [he,Real.norm_eq_abs,abs_div,abs_of_pos hp,div_le_iff₀ hp] at h
    exact h.trans_lt (mul_lt_mul_of_pos_right hR hp)
  have hz := abs_lt.mp hj
  push_cast at hz ⊢
  constructor
  · exact_mod_cast hz.1.le
  · exact_mod_cast hz.2

theorem raw_panel (hR : R < 16) (hf : Window f R) {B : ℝ} (hB : ∀ x, f x ≤ B) (x : S.I) :
    ENNReal.ofReal (f (place v S.o (S.loc x))) ≤ ENNReal.ofReal B * onPanel S v x := by
  by_cases hx : ‖place v S.o (S.loc x)‖ ≤ R
  · rw [onPanel,ite_eq_left (place_panel hR hx),mul_one]
    exact ENNReal.ofReal_le_ofReal (hB _)
  · rw [hf.outside _ (not_le.mp hx),ENNReal.ofReal_zero]
    exact zero_le

/-- The total from a start weight to the panel. -/
theorem panel_law (σ : S.I → ℝ≥0∞) {X : Reading S.I} (hX : Measurable X) :
    final S.graph σ [] (onPanel S v) X S.q =
      ∑ a, σ a * ∑ b ∈ S.panel v, Marked.total S.graph S.q a b X := by
  refine (final_law S.graph hX).trans (Finset.sum_congr rfl fun a _ => congrArg _ ?_)
  rw [← Finset.sum_subset (Finset.subset_univ (S.panel v)) fun x _ hx => by
    rw [onPanel,ite_eq_right hx,zero_mul]]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [onPanel,ite_eq_left hb,one_mul,Marked.law_total _ _ _ _ hX]

/-- The total from the active vertex to the panel. -/
theorem source_law {X : Reading S.I} (hX : Measurable X) :
    final S.graph (fun x => ENNReal.ofReal (active v S x)) [] (onPanel S v) X S.q =
      ENNReal.ofReal (S.row v)⁻¹ * ∑ b ∈ S.panel v, Marked.total S.graph S.q S.a b X := by
  rw [panel_law _ hX,Finset.sum_eq_single_of_mem S.a (Finset.mem_univ _) fun x _ hx => by
    rw [active,ite_eq_right hx,ENNReal.ofReal_zero,zero_mul],active,ite_eq_left rfl]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Arrival
end
