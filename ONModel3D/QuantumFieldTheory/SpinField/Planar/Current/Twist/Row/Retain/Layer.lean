module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Layer.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Damage.Past
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Partition

/-! Construct the actual experiment at an index. The surface and its
law are fixed once for the entire schedule. All previous tests use
the original locations even when the new test is widened. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain

open NonGaussian Budget MeasureTheory Filter Height Bridge
open Height.Wave hiding Table
open Height.Experiment
open scoped ENNReal Topology

theorem smooth {F : Space → ℝ} {N : ℕ} {d : ℝ} (h : Variation F N d) :
    Continuous (fderiv ℝ F) := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have ht : Tendsto (fun x => d * ‖x-y‖ * ‖fderiv ℝ F y‖ / (2:ℝ)^N) (𝓝 y) (𝓝 0) := by
    have hc : Continuous (fun x => d * ‖x-y‖ * ‖fderiv ℝ F y‖ / (2:ℝ)^N) := by fun_prop
    simpa using hc.tendsto y
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [Metric.ball_mem_nhds y (by positivity : 0 < 64 * (2:ℝ)^N)] with x hx
  rw [Metric.mem_ball,dist_eq_norm] at hx
  exact (le_div_iff₀ (by positivity)).mpr (h.bound x y hx.le)

namespace Layer
variable {p : Layer} {b : Site} {ω : Table} {I : Type} {loc : I → Site} {w : List I}
theorem Valid.widen_seven (hp : p.Valid) (hb : tile p.s.v b = tile p.s.v p.anchor)
    (he : screen loc p.K 7 p.s (Surface.level p.F ω p.δ p.k₀ p.k (p.old ++ [p.s]))
      ‖p.gradient ω‖ b w) : ω ∈ p.event loc p.k b w := by
  have hn := near.of_tile p p.k hb
  have hs : p.index p.k = p.s.u := by unfold index; have := hp.length; omega
  have h₀ := p.size_pos 0
  have hh := hp.lip le_rfl ω (x := Height.center (p.index p.k) b) (y := point b)
    (by linarith only [hn.center,h₀]) (by linarith only [hn.bound,h₀])
  have ht := mul_le_mul_of_nonneg_left (center_near (p.index p.k) b)
    (show (0:ℝ) ≤ 2*‖p.gradient ω‖ by positivity)
  rw [norm_sub_rev] at ht
  have hk : p.size p.k = (2:ℝ)^p.s.u := by rw [size,hs]
  rw [hs] at hh ht
  rw [hp.last] at hh
  have hw := screen_wide (A₁ := 30) he (by
    linarith only [(abs_le.mp hh).2,ht,mul_nonneg
      (by positivity : 0 ≤ (2:ℝ)^p.s.u) (norm_nonneg (p.gradient ω))])
  refine fun _ => ⟨hn,?_⟩
  simpa only [passes,hit,safe,origin,Function.comp_def,size_zero,hk,hp.last,
    ← center_congr hb] using! hw

end Layer

/-- One fixed experiment and its numerical and geometric assumptions. -/
structure Schedule (I E : Type) where
  graph : Bridge.Graph I E
  initial : I → ℝ
  start : I
  ends : Finset I
  loc : I → Site
  K : ℝ
  δ : ℝ
  τ : ℝ
  k₀ : ℕ
  k : ℕ
  J : ℕ
  N : ℕ
  X : ℕ → ℝ
  η : ℝ
  l : List Segment
  F : Space → ℝ
  nonneg : 0 ≤ initial
  large : 8 ≤ K
  positive : 0 < δ
  short : 0 < k₀
  long : 0 < k
  small : δ + 1/(k₀:ℝ)^2 ≤ 1/1000000
  ordered : Admissible X η k₀ k J N l
  variation : Variation F N (48*δ)

namespace Schedule

variable {I E : Type} (s : Schedule I E) {i : ℕ}

def stage (i : ℕ) (hi : i < s.l.length) : Stage I E Table :=
  ⟨s.graph,s.initial,s.start,s.ends,s.loc,law,Surface.value s.F s.δ s.k₀ s.k s.l,
    Surface.slope s.F s.δ s.k₀ s.k s.l,s.K,7,1-s.τ/2,s.l.take i,s.l[i]⟩

def layer (i : ℕ) (hi : i < s.l.length) (x : I) : Layer :=
  ⟨s.K,s.δ,s.k₀,s.k,s.J,s.l.take i,s.l[i],s.loc x,s.F,s.variation.diff,smooth s.variation⟩

theorem schedule (hi : i < s.l.length) :
    Admissible s.X s.η s.k₀ s.k s.J s.N (s.l.take i ++ s.l[i] :: s.l.drop (i+1)) := by
  rw [Surface.at_schedule _ hi]
  exact s.ordered

theorem valid (hi : i < s.l.length) : (s.stage i hi).Valid :=
  ⟨s.nonneg,s.large,old_order (s.schedule hi) s.short s.long,
    ((s.ordered.valid s.l[i] (List.getElem_mem hi)).lt s.short s.long).le,
    fun t _ b w => Surface.measurable_events s.variation _ _ _ _ _ _ _ t b w⟩

theorem layer_valid (hi : i < s.l.length) (hl : s.l[i].long = true) (x : I) :
    (s.layer i hi x).Valid :=
  ⟨s.large,s.positive,s.short,s.long,s.small,hl,s.X,s.η,s.N,
    (s.schedule hi).sublist ((List.Sublist.refl (s.l.take i)).append
      (List.singleton_sublist.mpr List.mem_cons_self)),s.variation⟩

theorem old (hi : i < s.l.length) (x : I) (e : (s.stage i hi).Ticket x)
    (h : ℕ) (ω : Table) (c : Coeff) :
    (s.stage i hi).prior x e ((s.layer i hi x).replace h ω c) =
      (s.stage i hi).prior x e ω := by
  have hu := Surface.prior_update (loc := s.loc) (K := s.K) (A := 7) (δ := s.δ)
    (r := 1-s.τ/2) (b := x) (w := e.word []) s.F (s.schedule hi) s.short s.long
    (Nat.sub_le s.l[i].v h) ω c
  rw [Surface.at_schedule _ hi] at hu
  exact hu

theorem relax (hi : i < s.l.length) (hl : s.l[i].long = true)
    {x b : I} (hb : b ∈ (s.stage i hi).targets x) {w : List I} {ω : Table}
    (he : ω ∈ (s.stage i hi).screens s.l[i] b w) :
    (s.layer i hi x).flag s.loc s.k ω (s.loc b) w = 1 := by
  have ht : tile s.l[i].v (s.loc b) = tile s.l[i].v (s.loc x) := Stage.tile_eq hb
  have hp : past s.l s.l[i] = s.l.take i := by
    have hw := past_eq (s.schedule hi) s.short s.long
    rw [Surface.at_schedule _ hi] at hw
    exact hw
  simp only [Stage.screens,stage,Height.test,Set.mem_ofPred_eq,Surface.value,Surface.slope,hp,
    center_congr ht] at he
  exact Set.indicator_of_mem ((s.layer_valid hi hl x).widen_seven ht he) _

variable [Fintype I] [Fintype E] [DecidableEq I]

def mass (i : ℕ) :=
  Height.mass law s.ends (ordinary s.graph s.initial s.start) (1-s.τ/2) s.l
    (Surface.events s.F s.loc s.K 7 s.δ s.k₀ s.k s.l) i

theorem at_mass (hi : i < s.l.length) :
    (s.stage i hi).incoming = s.mass i ∧ (s.stage i hi).outgoing = s.mass (i+1) := by
  simp only [mass,Height.mass,List.take_succ_eq_append_getElem hi]
  constructor <;> rfl

end Schedule
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain
end
