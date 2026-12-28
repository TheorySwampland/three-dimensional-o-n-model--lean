module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Margin.Terminal

/-! Keep the old weights attached to complete graph words. Cutting
at the first entrance to a tile neighborhood moves those weights
outside the integration over the remaining radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Stage

open MeasureTheory NonGaussian Budget Height Height.Experiment Bridge
open Height.Crossing
open Relative.Probe (frame)
open scoped ENNReal Classical

variable {I E Ω : Type} [MeasurableSpace Ω] {z : Stage I E Ω} {x b : I}

def atWord (z : Stage I E Ω) (x : I) (u : List I) :=
  ∫⁻ ω, Height.weight z.rate z.old z.screens x u ω ∂z.law

theorem Valid.prefix (h : z.Valid) (e : z.Ticket x) (v : List I) :
    z.atWord x (e.word v) = ∫⁻ ω, z.prior x e ω ∂z.law := by
  refine lintegral_congr fun ω => ?_
  rw [show e.word v = e.word [] ++ v by simp [Cut.word]]
  exact weight_at_arrival ((by norm_num : (2:ℝ) ≤ 8).trans h.large) h.ordered
    rfl ⟨e.val.2,by simp [Cut.word],e.property.1⟩

theorem Valid.word (h : z.Valid) (he : tile z.s.v (z.loc b) = tile z.s.v (z.loc x))
    (u : List I) : z.atWord b u = z.atWord x u := by
  refine lintegral_congr fun ω => weight_congr fun t ht => ?_
  obtain ⟨hn,hv⟩ := h.ordered t ht
  unfold screens
  rw [test_congr hv (tile_mono hn he)]

variable [Fintype I] [Fintype E] [DecidableEq I]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ c : ℝ}
    {T : Finset I} {f : (I → ℝ) → ℝ≥0∞}

def terminal (z : Stage I E Ω) (x : I) (T : Finset I) (f : (I → ℝ) → ℝ≥0∞) :=
  ∑ b ∈ T, ∑' u, z.atWord x u * Marked.read z.graph z.initial z.start b f u

def panel (z : Stage I E Ω) (x : I) :=
  Finset.univ.filter fun b => z.loc b ∈ frame (z.loc x) z.s.v

def Full (z : Stage I E Ω) (c : ℝ) : Prop :=
  ∀ y ∈ z.ends, ∀ q, z.Fresh y q → ∀ a,
    c * (∑ b ∈ z.panel y, response z.graph q a b) ≤
      ∑ b ∈ z.targets y, response z.graph q a b

def fine (z : Stage I E Ω) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (ρ : ℝ) (x : I) (r : I → ℝ) :=
  ENNReal.ofReal (Chain.harm z.graph (z.panel x) (z.panel x)
    (Relative.duration ν ρ z.s.v) r)

def lossRow (z : Stage I E Ω) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (ρ : ℝ) : z.Reading := fun x e q =>
  (∫⁻ ω, z.prior x e ω ∂z.law) *
    ∑ b ∈ z.panel x, Marked.total z.graph q e.val.2 b (z.fine ν ρ x)

theorem measurable_fine : Measurable (z.fine ν ρ x) :=
  (Chain.continuous_harm ..).measurable.ennreal_ofReal

theorem known_loss (z : Stage I E Ω) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (ρ : ℝ) : z.Known (z.lossRow ν ρ) := by
  intro x e
  exact (Finset.measurable_sum _ fun b _ =>
    Marked.total_measurable z.graph e.val.2 b (f := z.fine ν ρ x) measurable_fine).const_mul _

theorem read_first {u : List I} (hb : z.hit x b)
    (hu : Marked.read z.graph z.initial z.start b f u ≠ 0) :
    First (z.hit x) (fun _ => True) u := by
  cases u with
  | nil => exact (hu rfl).elim
  | cons j u =>
    have he : j = z.start ∧ finish j u = b := by
      by_contra hn
      exact hu (by rw [Marked.read,ite_eq_right hn])
    exact first_of_forall (List.mem_of_getLast? (by rw [finish_last,he.2])) hb (by simp)

theorem Valid.cut (h : z.Valid) (hf : Measurable f) (ht : ∀ b ∈ T, z.hit x b) :
    z.terminal x T f = ∑' e : z.Ticket x, arrival z.graph z.initial z.start e.val.2 e.val.1
      (fun t => (∫⁻ ω, z.prior x e ω ∂z.law) *
        ∑ b ∈ T, Marked.total z.graph (t 0) e.val.2 b f) := by
  have hm (j : I) : Measurable (fun t : Bridge.History I =>
      ∑ b ∈ T, Marked.total z.graph (t 0) j b f) :=
    Finset.measurable_sum T fun b _ => Marked.total_measurable z.graph _ b hf
  simp_rw [arrival_const_mul z.graph _ _ _ _ _ (hm _),
    arrival_sum z.graph T z.initial z.start _ _ (fun b => Marked.total_measurable z.graph _ b hf),Finset.mul_sum]
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [Cut.supported _ (fun _ hu => read_first (ht _ hb) (right_ne_zero_of_mul hu))]
  refine tsum_congr fun e => ?_
  simp_rw [h.prefix e,Cut.word,ENNReal.tsum_mul_left,Marked.suffix z.graph _ _ _ hf]

theorem Valid.compare (h : z.Valid) (hf : Measurable f) (ht : ∀ b ∈ T, z.hit x b)
    {Y : Finset I} (hy : ∀ b ∈ Y, z.hit x b) (R : ℝ≥0∞)
    (hh : ∀ q, z.Fresh x q → ∀ a, (∑ b ∈ T, Marked.total z.graph q a b f) ≤
      R * ∑ b ∈ Y, ENNReal.ofReal (response z.graph q a b)) :
    z.terminal x T f ≤ R * z.terminal x Y 1 := by
  rw [h.cut hf ht,h.cut (f := 1) measurable_const hy,← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun e => ?_
  have hm : Measurable (fun t : Bridge.History I =>
      ∑ b ∈ Y, Marked.total z.graph (t 0) e.val.2 b 1) :=
    Finset.measurable_sum Y fun b _ => Marked.total_measurable z.graph _ b (f := 1) measurable_const
  rw [← arrival_const_mul z.graph _ _ _ _ R (hm.const_mul _)]
  refine arrival_mono z.graph h.nonnegative fun t ht ht' hn => ?_
  have hq : z.Fresh x (t 0) := ⟨ht,ht',fun i hi => hn i fun hi' => e.property.2.1 _ hi' hi⟩
  simp only [Marked.total_one z.graph ht]
  rw [mul_left_comm R]
  exact mul_le_mul_right (hh _ hq _) _

theorem Valid.mass (h : z.Valid) :
    (∑ i : ↥z.tiles, z.terminal (z.pick i) (z.targets (z.pick i)) 1) = z.incoming := by
  have he := Finset.sum_fiberwise_of_maps_to (g := fun b : I => tile z.s.v (z.loc b))
    (s := z.ends) (t := z.tiles) (fun _ hb => Finset.mem_image_of_mem _ hb)
    (fun b => ∑' u, z.atWord b u * ordinary z.graph z.initial z.start b u)
  rw [← Finset.sum_attach,Finset.attach_eq_univ] at he
  refine Eq.trans ?_ he
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [terminal,targets,cell,pick_tile,Marked.read_one]
  exact Finset.sum_congr rfl fun b hb => tsum_congr fun u =>
    congrArg (· * ordinary z.graph z.initial z.start b u) (h.word
      (((Finset.mem_filter.mp hb).2).trans (z.pick_tile i).symm) u).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Stage
