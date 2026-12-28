module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Mix

/-! Chronological decomposition of the two successive masses. At
the parent entrance, all older weights can be evaluated on a single
prefix. Only the suffix is used for the new height test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Stage

open MeasureTheory NonGaussian Budget Height Height.Experiment Bridge
open scoped ENNReal Classical

variable {I E Ω : Type} [MeasurableSpace Ω] {z : Stage I E Ω} {x b : I}

theorem tile_eq (hb : b ∈ z.targets x) : tile z.s.v (z.loc b) = tile z.s.v (z.loc x) :=
  (Finset.mem_filter.mp hb).2

theorem Valid.hit (h : z.Valid) (hb : b ∈ z.targets x) : z.hit x b :=
  (enlarged_congr (tile_eq hb)).mp
    (enlarged_self ((by norm_num : (1:ℝ)/2 ≤ 8).trans h.large) _ _)

theorem Valid.before (h : z.Valid) (hb : b ∈ z.targets x)
    (e : z.Ticket x) (v : List I) (ω : Ω) :
    Height.weight z.rate z.old z.screens b (e.word v) ω = z.prior x e ω := by
  rw [show e.word v = e.word [] ++ v by simp [Cut.word]]
  exact weight_at_arrival ((by norm_num : (2:ℝ) ≤ 8).trans h.large) h.ordered
    (tile_eq hb) ⟨e.val.2,by simp [Cut.word],(enlarged_congr (tile_eq hb)).mpr e.property.1⟩

theorem Valid.after (h : z.Valid) (hb : b ∈ z.targets x) (e : z.Ticket x) (v : List I) :
    z.screens z.s b (e.word v) = z.screens z.s b (e.val.2 :: v) :=
  Set.ext fun _ => screen_drop_parent h.large h.length fun i hi he =>
    e.property.2.1 i hi ((enlarged_congr (tile_eq hb)).mp he)

theorem Valid.known_prior (h : z.Valid) (x : I) (e : z.Ticket x) : Measurable (z.prior x e) :=
  measurable_weight fun t ht => h.measured t ht _ _

theorem Valid.new_le (h : z.Valid) (hb : b ∈ z.targets x) (e : z.Ticket x)
    (v : List I) (ω : Ω) :
    Height.weight z.rate (z.old ++ [z.s]) z.screens b (e.word v) ω ≤
      ENNReal.ofReal (reserve z.rate z.s) * z.prior x e ω +
        (z.screens z.s b (e.val.2::v)).indicator (z.prior x e) ω := by
  have he : Height.weight z.rate (z.old ++ [z.s]) z.screens b (e.word v) ω =
      Height.weight z.rate z.old z.screens b (e.word v) ω *
        retain (ENNReal.ofReal (reserve z.rate z.s)) (ω ∈ z.screens z.s b (e.word v)) := by
    simp only [Height.weight,List.map_append,List.map_cons,List.map_nil,List.prod_append,
      List.prod_cons,List.prod_nil,mul_one]
  rw [he,h.before hb,h.after hb]
  by_cases hm : ω ∈ z.screens z.s b (e.val.2::v)
  · rw [retain_of_mem hm,mul_one,Set.indicator_of_mem hm]
    exact le_add_self
  rw [retain_of_notMem hm,mul_comm]
  exact le_self_add

variable [Fintype I] [Fintype E] [DecidableEq I]

def afterCut (z : Stage I E Ω) (x : I) (T : Finset I)
    (F : z.Ticket x → I → List I → ℝ≥0∞) :=
  ∑' e : z.Ticket x, ∑ b ∈ T, ∑' v,
    F e b (e.val.2::v) * ordinary z.graph z.initial z.start b (e.word v)

theorem atCell_eq (f : z.Reading) (x : I) (T : Finset I)
    (F : z.Ticket x → I → List I → ℝ≥0∞)
    (h : ∀ e q, f x e q = row z.graph q e.val.2 T (F e)) :
    z.atCell f x = z.afterCut x T F := by
  refine tsum_congr fun e => ?_
  simp_rw [h e,row]
  rw [arrival_sum z.graph T z.initial z.start _ _
    (F := fun b t => Bridge.tested z.graph (t 0) e.val.2 b (F e b))
    (fun b => (Bridge.measurable_tested z.graph _ _ _).comp (measurable_pi_apply 0))]
  exact Finset.sum_congr rfl fun _ _ => (arrival_tested z.graph ..).symm

def cellLaw (z : Stage I E Ω) (Z : I → List I → Ω → ℝ≥0∞) (x : I) :=
  ∑' e : z.Ticket x, ∑ b ∈ z.targets x, ∑' v,
    (∫⁻ ω, Z b (e.word v) ω ∂z.law) * ordinary z.graph z.initial z.start b (e.word v)

theorem Valid.split (h : z.Valid) (Z : I → List I → Ω → ℝ≥0∞) :
    Height.total z.law z.ends (ordinary z.graph z.initial z.start) Z =
      ∑ i : ↥z.tiles, z.cellLaw Z (z.pick i) := by
  let F (b : I) w := (∫⁻ ω, Z b w ω ∂z.law) * ordinary z.graph z.initial z.start b w
  have he := Finset.sum_fiberwise_of_maps_to (g := fun b : I => tile z.s.v (z.loc b))
    (s := z.ends) (t := z.tiles) (fun _ hb => Finset.mem_image_of_mem _ hb)
    (fun b => ∑' w, F b w)
  rw [← Finset.sum_attach,Finset.attach_eq_univ] at he
  refine he.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [cellLaw,Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  have hi : z.targets (z.pick i) =
      z.ends.filter (fun b => tile z.s.v (z.loc b) = i.val) := by
    simp only [targets,cell,pick_tile]
  rw [← hi]
  exact Finset.sum_congr rfl fun b hb => Cut.supported _
    (fun _ hw => ordinary_first z.graph z.initial (right_ne_zero_of_mul hw) (h.hit hb))

theorem start_at (z : Stage I E Ω) (x : I) :
    z.atCell z.startRow x =
      z.afterCut x (z.targets x) (fun e _ _ => ∫⁻ ω, z.prior x e ω ∂z.law) := by
  refine atCell_eq _ _ _ _ fun e q => ?_
  simp only [startRow,row,Bridge.tested,Pi.one_apply,one_mul,Finset.mul_sum,ENNReal.tsum_mul_left]

theorem Valid.incoming_eq (h : z.Valid) : z.incoming = z.mix z.startRow := by
  rw [incoming,h.split,mix]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [start_at]
  refine tsum_congr fun e => Finset.sum_congr rfl fun b hb => tsum_congr fun v => ?_
  simp_rw [h.before hb e v]

theorem Valid.cell_le (h : z.Valid) (x : I) :
    z.cellLaw (Height.weight z.rate (z.old ++ [z.s]) z.screens) x ≤
      ENNReal.ofReal (reserve z.rate z.s) * z.atCell z.startRow x + z.atCell z.passRow x := by

  have he : z.atCell z.passRow x = z.afterCut x (z.targets x) (z.pass x) :=
    atCell_eq _ _ _ _ (fun _ _ => rfl)
  rw [start_at,he,afterCut,afterCut,← ENNReal.tsum_mul_left,← tsum_add]
  refine tsum_le_tsum fun e => ?_
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun _ hb => ?_
  rw [← ENNReal.tsum_mul_left,← tsum_add]
  refine tsum_le_tsum fun v => ?_
  rw [pass,← mul_assoc,← add_mul,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left ((h.known_prior x e).const_mul _)]
  exact mul_le_mul_left (lintegral_mono (h.new_le hb e v)) _

theorem Valid.outgoing_le (h : z.Valid) :
    z.outgoing ≤ ENNReal.ofReal (reserve z.rate z.s) * z.incoming + z.mix z.passRow := by
  rw [outgoing,h.split,h.incoming_eq,mix,mix,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => h.cell_le _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Stage
