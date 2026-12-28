module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Layer.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Arrival.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Local.Region
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Mark.Cost

/-! A thin neighborhood of each cone mark is excluded by the actual
partial height. The occupancy cost of the excluded sites is compared
word by word with survival on the original finite graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Layer

open NonGaussian Budget MeasureTheory Filter Height
open Height.Wave hiding Table
open Height.Experiment
open scoped ENNReal Topology Classical

variable {p : Layer} {j h t u : ℕ} {b y z : Site} {x : Space}
    {ω : Table} {I : Type} {loc : I → Site} {w : List I} {c : ℝ}

def cone (p : Layer) (c : ℝ) (t : ℕ) (ω : Table) (b y : Site) : Prop :=
  p.size t ≤ ‖point y-point b‖ ∧ ‖point y-point b‖ < 2*p.size t ∧
    c*p.size t*‖p.gradient ω‖ < p.gradient ω (point y-point b)

theorem cone.dist_lower (he : p.cone c t ω b y) : p.size t ≤ 2 * dist y b :=
  he.1.trans (point_le ..)

theorem cone.dist_upper (he : p.cone c t ω b y) : dist y b ≤ 2*p.size t :=
  (site_le ..).trans he.2.1.le

theorem cone.direction (hp : p.Valid) :
    p.cone c t ω b y ↔ p.size t ≤ ‖point y-point b‖ ∧ ‖point y-point b‖ < 2*p.size t ∧
      c*p.size t < @inner ℝ Space _ (Normal.direction (p.gradient ω)).val (point y-point b) := by
  rw [Normal.direction_inner (hp.gradient_pos _),lt_div_iff₀ (hp.gradient_pos _)]
  rfl

theorem cone.measurable (p : Layer) (c : ℝ) (t : ℕ) (b y : Site) :
    MeasurableSet {ω | p.cone c t ω b y} := by
  have : OpensMeasurableSpace Coeff := inferInstance
  have : SecondCountableTopology Coeff := inferInstance
  have : OpensMeasurableSpace Table := Pi.opensMeasurableSpace
  by_cases h : p.size t ≤ ‖point y-point b‖ ∧ ‖point y-point b‖ < 2*p.size t
  · simp only [cone,h.1,h.2,true_and]
    exact measurableSet_lt ((p.continuous_gradient.norm.measurable).const_mul _)
      ((p.continuous_gradient.clm_apply continuous_const).measurable)
  simp [cone,← and_assoc,h]

theorem cone.margin (he : p.cone c t ω b y) (hc : c ≤ 1)
    (hz : 16*dist z y ≤ c*p.size t) :
    p.size t ≤ 4*dist z b ∧ dist z b ≤ 3*p.size t ∧
    ‖point z-point b‖ ≤ 3*p.size t ∧
    c/2*p.size t*‖p.gradient ω‖ < p.gradient ω (point z-point b) := by
  have hv := mul_le_mul_of_nonneg_right hc (p.size_pos t).le
  have hn := he.dist_lower
  have hu := he.dist_upper
  have ht := point_le z y
  have hm : ‖point z-point b‖ ≤ 3*p.size t := by
    linarith only [norm_sub_le_norm_sub_add_norm_sub (point z) (point y) (point b),
      he.2.1,ht,hz,hv,p.size_pos t]
  refine ⟨by linarith only [dist_triangle_left y b z,dist_comm z y,hn,hz,hv,p.size_pos t],
    (site_le ..).trans hm,hm,?_⟩
  have hs := (p.gradient ω).le_opNorm (point y-point z)
  rw [Real.norm_eq_abs,norm_sub_rev,map_sub] at hs
  have hg := norm_nonneg (p.gradient ω)
  have hl : ‖point z-point y‖ ≤ c/2*p.size t := by linarith only [ht,hz,dist_nonneg (x := z) (y := y)]
  have hd := he.2.2
  rw [map_sub] at hd ⊢
  linarith only [hd,(abs_le.mp hs).2,mul_le_mul_of_nonneg_left hl hg]

theorem cone.inside (he : p.cone c t ω b y) (hc : c ≤ 1)
    (hz : 16*dist z y ≤ c*p.size t) (hb : p.near j b) :
    Inside p.origin (8*p.size 0) (point z) := by
  have hu := (he.margin hc hz).2.1
  exact (Inside.trans hb (site_inside.mpr hu)).mono (by
    linarith only [p.size_le j,p.size_le t,p.size_pos 0])

theorem cone.in_frame (he : p.cone c t ω b y) (hc : c ≤ 1)
    (hz : 16*dist z y ≤ c*p.size t) (hb : p.near j b) :
    z ∈ Relative.Probe.frame p.anchor p.s.v := by
  apply Relative.Probe.frame_inside
  have hu := (he.margin hc hz).2.1
  refine Local.inside_region (((inside_cell p.s.v p.anchor).symm.trans
    (Inside.trans hb (site_inside.mpr hu))).mono ?_)
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_two,← size_zero]
  linarith only [p.size_le j,p.size_le t,p.size_pos 0]

theorem Valid.linear_error (hp : p.Valid) (hj : j ≤ p.k)
    (hd : 3100*p.drift ≤ c/16) (hb : p.near j b)
    (hz : Inside p.origin (8*p.size 0) (point z)) (ω : Table) :
    |p.level j ω (point z) - p.level j ω (point b) - p.gradient ω (point z-point b)| ≤
      c/16 * ‖p.gradient ω‖ * ‖point z-point b‖ := by
  let F := p.level j ω
  let D := p.gradient ω
  have hf : Differentiable ℝ F := (hp.variation hj ω).diff
  have he : ‖point z-p.origin‖ ≤ 16*p.size 0 := hz.norm_sub.trans_eq (by ring)
  have hh := (convex_closedBall p.origin (31*p.size 0)).norm_image_sub_le_of_norm_fderiv_le
    (f := F - ⇑D) (C := c/16 * ‖D‖)
    (fun u _ => (hf u).sub D.differentiableAt)
    (by
      intro u hu
      rw [fderiv_sub (hf u) D.differentiableAt,D.fderiv]
      exact (hp.control hj ω (by rwa [Metric.mem_closedBall,dist_eq_norm] at hu)).trans
        (mul_le_mul_of_nonneg_right hd (norm_nonneg _)))
    (x := point b) (y := point z)
    (by rw [Metric.mem_closedBall,dist_eq_norm]; linarith only [hb.bound,p.size_pos 0])
    (by rw [Metric.mem_closedBall,dist_eq_norm]; linarith only [he,p.size_pos 0])
  rw [Real.norm_eq_abs,Pi.sub_apply,Pi.sub_apply,sub_sub_sub_comm,← map_sub] at hh
  exact hh

theorem cone.forbidden (hp : p.Valid) (he : p.cone c t ω b y)
    (hc : 0 < c) (hc' : c ≤ 1) (hd : 3100*p.drift ≤ c/16) (hj : j ≤ p.k)
    (hgap : 120*p.size j ≤ c*p.size t) (hb : p.near j b)
    (hz : 16*dist z y ≤ c*p.size t) : ¬p.safe j ω b z := by
  have hi := he.inside hc' hz hb
  obtain ⟨_,_,h₁,h₂⟩ := he.margin hc' hz
  have ha := hp.linear_error hj hd hb hi ω
  have hg := hp.gradient_pos ω
  have h₃ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ c/16 * ‖p.gradient ω‖ by positivity)
  intro hs
  linarith only [h₂,h₃,(abs_le.mp ha).1,hs hi,mul_le_mul_of_nonneg_right hgap hg.le,
    mul_nonneg (mul_pos hc (p.size_pos t)).le hg.le]

theorem Valid.gap (hp : p.Valid) (hj : j ≤ p.k) (ht : t ≤ j)
    (h : 120 ≤ c * (2:ℝ)^(j-t)) : 120*p.size j ≤ c*p.size t := by
  rw [ratio ht (hj.trans hp.le),← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (p.size_pos _).le

theorem fine_of_gap (p : Layer) {n : ℕ} (h : 100*(p.K+6) ≤ (2:ℝ)^n)
    (hn : n ≤ j) : p.fine j := by
  exact h.trans (dyadic_le hn)

open Bridge.Prediction (region mem_region)
open Relative.Probe (frame)
open Height.Local (tile_near)
variable {B : ℕ}

theorem near.panel (hn : p.near j b) : b ∈ frame p.anchor p.s.v := by
  apply Relative.Probe.frame_inside
  refine Local.inside_region (((inside_cell p.s.v p.anchor).symm.trans hn).mono ?_)
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_two,← size_zero]
  linarith only [p.size_le j,p.size_pos 0]

theorem margin_size (hu : u ≤ p.index t) (h : 16*(B:ℝ) ≤ c*2^u) :
    16 * (↑(B*2^(p.index t-u):ℕ):ℝ) ≤ c*p.size t := by
  have he : p.size t = 2^u * (2:ℝ)^(p.index t-u) := by
    rw [size,← pow_add,Nat.add_sub_of_le hu]
  rw [he,← mul_assoc,Nat.cast_mul,Nat.cast_pow,Nat.cast_two,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem cone.halo (he : p.cone c t ω b y) (hc' : c ≤ 1) (hb : p.near j b)
    (hu : u ≤ p.index t) (hr : 16*(B:ℝ) ≤ c*2^u)
    (hz : z ∈ region y (B*2^(p.index t-u))) :
    z ∈ frame p.anchor p.s.v ∧ p.size t ≤ 4*dist z b ∧ dist z b ≤ 3*p.size t ∧
      16 * dist z y ≤ c*p.size t := by
  have hw := site_inside.mp (Local.near hz)
  have hi := (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 16)).trans
    (margin_size hu hr)
  obtain ⟨h₁,h₂,_⟩ := he.margin hc' hi
  exact ⟨he.in_frame hc' hi hb,h₁,h₂,hi⟩

theorem tile_region (hB : 1 ≤ B) (h : tile u z = tile u y) :
    z ∈ region y (B*2^u) := by
  rw [mem_region,Critical.mem_box_norm,← dist_eq_norm,Nat.cast_mul,Nat.cast_pow,Nat.cast_two]
  exact (tile_near h).le.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hB))

open Bridge Bridge.Prediction
open Height.Local (corner)
open NearLeg (width)

variable {S : Arrival} {ℓ : ℕ} {d e : S.I}

def close (p : Layer) (S : Arrival) (t : ℕ) (b : Site) :=
  (S.panel p.s.v).filter fun z => dist (S.loc z) b ≤ 4*p.size t

def shell (p : Layer) (S : Arrival) (c : ℝ) (t : ℕ) (ω : Table) (b : Site) :=
  Finset.univ.filter fun z : S.I => p.cone c t ω b (S.loc z)

def localEnds (p : Layer) (S : Arrival) :=
  (S.panel p.s.v).filter fun d => p.near 0 (S.loc d)

theorem in_shell : e ∈ p.shell S c t ω b ↔ p.cone c t ω b (S.loc e) := by
  simp only [shell, Finset.mem_filter, Finset.mem_univ, true_and]

theorem in_close : e ∈ p.close S t b ↔ e ∈ S.panel p.s.v ∧ dist (S.loc e) b ≤ 4*p.size t :=
  Finset.mem_filter

def Inner (p : Layer) (S : Arrival) : Prop := S.o = p.anchor ∧ S.Ready 16 p.s.v

theorem Inner.panel (h : p.Inner S) : e ∈ S.panel p.s.v ↔ S.loc e ∈ frame p.anchor p.s.v := by
  rw [Arrival.mem_panel, h.1]

theorem Inner.left (h : p.Inner S) (he : e ∈ S.panel p.s.v) : S.P (S.loc e) = e :=
  h.2.left e (Arrival.panel_subset le_rfl (Arrival.mem_panel.mp he))

theorem Inner.inj (h : p.Inner S) : Set.InjOn S.loc (↑(S.panel p.s.v) : Set S.I) :=
  fun _ he _ hd hh => (h.left he).symm.trans ((congrArg S.P hh).trans (h.left hd))

theorem Inner.right (h : p.Inner S) (hz : z ∈ frame p.anchor p.s.v) :
    S.loc (S.P z) = z :=
  h.2.right z (Arrival.panel_subset le_rfl (by rwa [h.1]))

theorem Inner.clock (h : p.Inner S) (hz : z ∈ frame p.anchor p.s.v) :
    S.q (S.P z) = 1 :=
  h.2.clock z (Arrival.panel_subset le_rfl (by rwa [h.1]))

structure Protected (p : Layer) (c : ℝ) (B u t j : ℕ) : Prop where
  valid : p.Valid
  small : c ≤ 1
  pos : 0 < c
  drift : 3100*p.drift ≤ c/16
  depth : j ≤ p.k
  gap : 120*p.size j ≤ c*p.size t
  available : u ≤ p.index t
  width : 16*(B:ℝ) ≤ c*2^u

structure Ready (p : Layer) (c : ℝ) (B u ℓ : ℕ) : Prop where
  valid : p.Valid
  small : c ≤ 1
  pos : 0 < c
  drift : 3100*p.drift ≤ c/16
  gap : 120 ≤ c * (2:ℝ)^ℓ
  layer : 100*(p.K+6) ≤ (2:ℝ)^ℓ
  available : u ≤ p.s.u
  width : 16*(B:ℝ) ≤ c*2^u
  delay : 0 < ℓ

theorem Ready.safe {i : ℕ} (h : p.Ready c B u ℓ) (hj : j ≤ p.k)
    (hi : i ∈ Finset.Ico ℓ (j+1)) :
    p.fine j ∧ j-i < j ∧ p.Protected c B u (j-i) j := by
  obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp hi
  have he := h.valid.length
  have hm := h.delay
  refine ⟨p.fine_of_gap h.layer (by omega),by omega,
    h.valid,h.small,h.pos,h.drift,hj,h.valid.gap hj (Nat.sub_le _ _) ?_,?_,h.width⟩
  · exact h.gap.trans (mul_le_mul_of_nonneg_left (dyadic_le (by omega)) h.pos.le)
  exact h.available.trans (by unfold index; omega)

/-- The one-tile estimate is requested only for tiles whose wider
neighborhood remained unchanged when the old endpoint was reached. -/
def Rate (p : Layer) (S : Arrival) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (ρ M : ℝ) (B : ℕ) : Prop :=
  ∀ n ≤ p.s.v, ∀ y : Site, region y (B*2^n) ⊆ frame p.anchor p.s.v →
    ∀ r : S.I → ℝ, 0 ≤ r → r ≤ S.q → (∀ z ∈ region y (B*2^n), r (S.P z) = 1) →
    ∀ d ∈ S.panel p.s.v,
      (∀ z ∈ Relative.block (corner n y) n, (2:ℝ)^n ≤ dist (S.loc d) z) → ∀ a : S.I,
      let D := (Relative.block (corner n y) n).image S.P
      Trial.markMass S.graph r a {d} D ≤ M * width ν ρ n * ∑ z ∈ D, response S.graph r a z

open Relative (duration duration_pos)
open Long.Layer (fee fee_nonneg unit unit_pos)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {V : ℝ}

def marked (p : Layer) (S : Arrival) (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ c : ℝ)
    (t : ℕ) (ω : Table) (d : S.I) (z : S.I → ℝ) :=
  ENNReal.ofReal (Marked.unitTime (p.shell S c t ω (S.loc d)) (duration ν ρ (p.index t)) z)

def exposure (p : Layer) (S : Arrival) (ν : ProbabilityMeasure (SpinConfiguration 2)) (V c : ℝ)
    (j ℓ : ℕ) (ω : Table) (d : S.I) (r : S.I → ℝ) :=
  ∑ i ∈ Finset.Ico ℓ (j+1),
    V * Marked.unitTime (p.shell S c (j-i) ω (S.loc d)) (unit ν p.s.v (j-i)) r

def damping (p : Layer) (S : Arrival) (ν : ProbabilityMeasure (SpinConfiguration 2)) (V c : ℝ)
    (j ℓ : ℕ) (ω : Table) (d : S.I) (r : S.I → ℝ) :=
  ENNReal.ofReal (Real.exp (-p.exposure S ν V c j ℓ ω d r))

def survival (p : Layer) (S : Arrival) (ν : ProbabilityMeasure (SpinConfiguration 2)) (V c : ℝ)
    (j ℓ : ℕ) (ω : Table) :=
  ∑ d ∈ p.localEnds S, Marked.total S.graph S.q S.a d (p.damping S ν V c j ℓ ω d)

theorem measurable_damping (p : Layer) (S : Arrival) (ν : ProbabilityMeasure (SpinConfiguration 2)) (V c : ℝ)
    (j ℓ : ℕ) (ω : Table) (d : S.I) : Measurable (p.damping S ν V c j ℓ ω d) := by
  have he : Measurable (p.exposure S ν V c j ℓ ω d) :=
    Finset.measurable_sum _ fun i _ => (Marked.measurable_unitTime _ _).const_mul _
  exact he.neg.exp.ennreal_ofReal

theorem survival_law (p : Layer) (S : Arrival) (ν : ProbabilityMeasure (SpinConfiguration 2)) (V c : ℝ)
    (j ℓ : ℕ) (ω : Table) :
    p.survival S ν V c j ℓ ω =
      ∑ d ∈ p.localEnds S, ∫⁻ h, p.damping S ν V c j ℓ ω d (h 0) ∂Marked.law S.graph S.q S.a d :=
  Finset.sum_congr rfl fun _ _ => Marked.law_total _ _ _ _ (p.measurable_damping S ..)

theorem penalty (p : Layer) (S : Arrival) (hν : IsFreeBoundaryState betaChi ν) (hV : 0 ≤ V) (ρ c : ℝ)
    (j ℓ : ℕ) (ω : Table) (d : S.I) (r : S.I → ℝ) :
    1 ≤ p.damping S ν V c j ℓ ω d r +
      ∑ i ∈ Finset.Ico ℓ (j+1),
        ENNReal.ofReal (fee ν ρ V p.s.v (j-i)) * p.marked S ν ρ c (j-i) ω d r := by
  unfold damping exposure
  refine (Marked.exp_charge _ _).trans_eq (congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_))
  rw [marked,← ENNReal.ofReal_mul (fee_nonneg hν hV ..)]
  congr 1
  have hd := duration_pos hν ρ (p.s.v-(j-i))
  unfold Marked.unitTime fee index
  field_simp

theorem pay_word (p : Layer) (S : Arrival) (hν : IsFreeBoundaryState betaChi ν) (hV : 0 ≤ V) (ρ c : ℝ)
    (j ℓ : ℕ) (ω : Table) (d : S.I) (v : List S.I) :
    ordinary S.graph S.q S.a d v ≤ Marked.read S.graph S.q S.a d (p.damping S ν V c j ℓ ω d) v +
      ∑ i ∈ Finset.Ico ℓ (j+1), ENNReal.ofReal (fee ν ρ V p.s.v (j-i)) *
        Marked.read S.graph S.q S.a d (p.marked S ν ρ c (j-i) ω d) v :=
  Marked.pay S.graph S.q S.a d (p.measurable_damping S ..)
    (fun _ _ => (Marked.measurable_unitTime _ _).ennreal_ofReal) (p.penalty S hν hV ρ c j ℓ ω d) v

def escaped (p : Layer) (S : Arrival) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (V c : ℝ) (j ℓ : ℕ) (W : Table → ℝ≥0∞) :=
  ∫⁻ ω, W ω * p.survival S ν V c j ℓ ω ∂law

def Old (p : Layer) (W : Table → ℝ≥0∞) :=
  Measurable W ∧ ∀ h < p.k, ∀ ω v, W (p.replace h ω v) = W ω

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Layer
end
