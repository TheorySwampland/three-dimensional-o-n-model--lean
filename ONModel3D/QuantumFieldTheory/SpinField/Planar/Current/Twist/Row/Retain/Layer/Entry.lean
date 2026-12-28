module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Layer.Geometry

/-! Compare two depths using the common parent offset. The first
entrance for every candidate child is measured on one fixed suffix,
so the angular estimate applies to their actual chronological order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain

open NonGaussian Budget MeasureTheory Filter
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height
open Height.Wave hiding Table
open Height.Experiment
open scoped ENNReal Topology
namespace Layer

variable {p : Layer} {j h t u : ℕ} {b y z : Site} {x : Space}
    {ω : Table} {I : Type} {loc : I → Site} {w : List I}

theorem site_inside {r : ℝ} : Inside (point b) r (point y) ↔ dist y b ≤ r := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := QFTInfra.LatticeMaximalCorrelation.exists_dist_eq_coord y b
    rw [hi]
    exact h i
  intro h i
  simpa only [Int.dist_eq] using! (dist_le_pi_dist y b i).trans h

theorem site_le (y b : Site) : dist y b ≤ ‖point y-point b‖ := by
  refine site_inside.mp fun i => ?_
  exact abs_coord_le (point y-point b) i

theorem point_le (y b : Site) : ‖point y-point b‖ ≤ 2 * dist y b :=
  Inside.norm_sub (site_inside.mpr le_rfl)

theorem fine.pos (hp : p.Valid) (hf : p.fine h) : 0 < h := by
  by_contra! hn
  rw [fine,show h = 0 by omega,pow_zero] at hf
  linarith only [hf,hp.large]

theorem fine.mono (hf : p.fine h) (hh : h ≤ j) : p.fine j := le_trans hf (dyadic_le hh)

theorem near.move (hb : p.near j b) (hr : 2*p.size j ≤ p.size h)
    (hy : dist y b ≤ p.size h/2) : p.near h y := by
  exact (Inside.trans hb (site_inside.mpr hy)).mono (by linarith only [hr])

theorem hit.move (hp : p.Valid) (hz : p.hit j b z) (hr : 2*p.size j ≤ p.size h)
    (hy : dist y b ≤ p.size h/2) : p.hit h y z := by
  refine ((site_inside.mpr hy).symm.trans hz).mono ?_
  have hk : 0 ≤ p.K+4 := by linarith only [hp.large]
  linarith only [mul_le_mul_of_nonneg_left hr hk,
    mul_le_mul_of_nonneg_right hp.large (p.size_pos h).le,p.size_pos h]

theorem safe.move (hp : p.Valid) (hj : j ≤ p.k) (hh : h ≤ j) (hb : p.near j b)
    (hr : 2*p.size j ≤ p.size h) (hy : dist y b ≤ p.size h/2)
    (hz : p.safe j ω b z) : p.safe h ω y z := by
  intro hx
  have h₀ := p.size_pos 0
  have h₁ : ‖point z-p.origin‖ ≤ 16*p.size 0 := hx.norm_sub.trans_eq (by ring)
  have hu := hp.difference hh hj ω h₁
  have hv := hp.difference hh hj ω (x := point b) (by linarith only [hb.bound,h₀])
  have ht := hp.lip (hh.trans hj) ω (x := point b) (y := point y)
    (by linarith only [hb.bound,h₀]) (by linarith only [(hb.move hr hy).bound,h₀])
  have hd : ‖point b - point y‖ ≤ p.size h := by
    rw [norm_sub_rev]
    linarith only [point_le y b,hy]
  have ha := ht.trans (mul_le_mul_of_nonneg_left hd (by positivity))
  have hg := norm_nonneg (p.gradient ω)
  linarith only [(abs_le.mp hu).1,(abs_le.mp hv).2,(abs_le.mp ha).2,hz hx,
    mul_le_mul_of_nonneg_right hr hg,mul_nonneg (p.size_pos h).le hg]

theorem Valid.retain (hp : p.Valid) (hj : j ≤ p.k) (ht : t ≤ j)
    (he : ω ∈ p.event loc j b w) (hy : dist y b ≤ 4*p.size t) :
    ω ∈ p.event loc (t-4) y w := by
  intro hf
  have hh := fine.pos hp hf
  have hd : p.size (t-4) = 16 * p.size t := by
    rw [ratio (Nat.sub_le t 4) (ht.trans (hj.trans hp.le)),show t-(t-4)=4 by omega]
    norm_num
  have hh' := (Nat.sub_le t 4).trans ht
  obtain ⟨hb,hw⟩ := he (hf.mono hh')
  have hr : 2*p.size j ≤ p.size (t-4) := by
    linarith only [hd,p.antitone ht,p.size_pos t]
  have hdist : dist y b ≤ p.size (t-4)/2 := by linarith only [hd,hy,p.size_pos t]
  exact ⟨hb.move hr hdist,First.weaken hw (fun _ h => hit.move hp h hr hdist)
    (fun _ h => safe.move hp hj hh' hb hr hdist h)⟩

def child (p : Layer) (j : ℕ) : Segment := ⟨p.index j,p.s.v,true⟩

def arrives (p : Layer) (loc : I → Site) (j : ℕ) (w : List I) (b : Site) :=
  ∃ z ∈ w, enlarged (p.K+6) (p.index j) b (loc z)

def time (p : Layer) (loc : I → Site) (j : ℕ) (w : List I) (b : Site) :=
  firstStep loc (p.K+6) (p.child j) w b

def entryPoint (p : Layer) (loc : I → Site) (j : ℕ) (w : List I) (b : Site) :=
  point (position loc w (p.time loc j w b))

def common (p : Layer) (loc : I → Site) (j : ℕ) (ω : Table) (b : Site) (w : List I) :=
  First (enlarged (p.K+6) (p.index j) b ∘ loc)
    (fun i => Inside p.origin (8*p.size 0) (point (loc i)) →
      p.level j ω (point (loc i)) ≤ p.level j ω (center (p.index j) b) +
        32 * p.size j * ‖p.gradient ω‖) w

theorem common.congr (h : tile (p.index j) y = tile (p.index j) b) :
    p.common loc j ω y w ↔ p.common loc j ω b w := by
  simp only [common,enlarged,Function.comp_def,center_congr h]

theorem common.arrives (h : p.common loc j ω b w) : p.arrives loc j w b :=
  First.hit_mem h

theorem Valid.common_of_passes (hp : p.Valid) (hj : j ≤ p.k) (hn : p.near j b)
    (hh : p.passes loc j ω b w) : p.common loc j ω b w := by
  have h₀ := p.size_pos 0
  have hc := hp.lip hj ω (x := point b) (y := center (p.index j) b)
    (by linarith only [hn.bound,h₀]) (by linarith only [hn.center,h₀])
  have he : ‖point b - center (p.index j) b‖ ≤ p.size j := center_near _ _
  have ht := (abs_le.mp hc).2.trans (mul_le_mul_of_nonneg_left he (by positivity))
  refine First.weaken hh ?_ ?_
  · intro i hi
    refine ((inside_cell (p.index j) b).trans hi).mono ?_
    change p.size j / 2 + (p.K+4)*p.size j ≤ (p.K+6)*p.size j
    linarith only [p.size_pos j]
  · intro i hi hi'
    linarith only [ht,hi hi']

theorem arrives.close (hh : p.arrives loc j w b) :
    ‖p.entryPoint loc j w b-center (p.index j) b‖ ≤ 2*(p.K+6)*p.size j :=
  hit_close (s := p.child j) hh

theorem Valid.entry_inside (hp : p.Valid) (hj : j ≤ p.k) (hf : p.fine j)
    (hb : p.near j b) (he : p.arrives loc j w b) :
    Inside p.origin (8*p.size 0) (p.entryPoint loc j w b) := by
  have hi := entry_hit (loc := loc) (P := enlarged (p.K+6) (p.index j) b) he
  refine ((hb.trans (inside_cell (p.index j) b).symm).trans hi).mono ?_
  change p.size 0 / 2 + p.size j + p.size j / 2 + (p.K+6)*p.size j ≤ 8*p.size 0
  linarith only [hp.scale hj hf,p.size_le j,p.size_pos 0]

theorem Valid.pass_before (hp : p.Valid) (hh : h < j) (hj : j ≤ p.k) (hf : p.fine j)
    (hb : p.near j b) (hy : p.near j y) (he : p.arrives loc j w y)
    {c : Coeff} (hc : p.common loc j (p.replace h ω c) b w)
    (ht : p.time loc j w y < p.time loc j w b) :
    p.current h ω c (p.suffix h j ω (p.entryPoint loc j w y)) ≤
      p.current h ω c (p.suffix h j ω (center (p.index j) b)) +
        64 * p.size j * ‖fderiv ℝ (p.current h ω c) (p.suffix h j ω (center (p.index j) b))‖ := by
  have hu := earlier (loc := loc)
    (P := fun z => Inside p.origin (8*p.size 0) (point z) →
      p.level j (p.replace h ω c) (point z) ≤
        p.level j (p.replace h ω c) (center (p.index j) b) +
        32 * p.size j * ‖p.gradient (p.replace h ω c)‖)
    hc ht (hp.entry_inside hj hf hy he)
  rw [hp.peel hh hj,hp.gradient_replace] at hu
  refine hu.trans (add_le_add le_rfl ?_)
  have hv := hp.current_gradient hh hj ω c
    (x := center (p.index j) b) (by linarith only [hb.center,p.size_pos 0])
  linarith only [mul_le_mul_of_nonneg_left hv (p.size_pos j).le]

def choices (p : Layer) (loc : I → Site) (h j : ℕ) (ω : Table) (w : List I) (x : Site) :
    Set Coeff := {c | p.common loc j (p.replace h ω c) x w}

def angular (K δ : ℝ) := Normal.rate 18 (1/2) 1 64 (4*(K+6)) / δ^2

theorem angular_pos {K δ : ℝ} (hK : 0 ≤ K) (hd : 0 < δ) : 0 < angular K δ :=
  div_pos (Normal.rate_pos (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by positivity)) (by positivity)

theorem Valid.count (hp : p.Valid) (ht : t ≤ j) (hh : h ≤ t) (hh' : h < j)
    (hj : j ≤ p.k) (hf : p.fine j)
    {T : Finset I} (hn : ∀ i ∈ T, p.near j (loc i))
    (he : ∀ i ∈ T, p.arrives loc j w (loc i))
    (hy : ∀ i ∈ T, dist (loc i) y ≤ 4*p.size t)
    (hi : Set.InjOn (fun i => tile (p.index j) (loc i)) (T : Set I)) (ω : Table) :
    ∑ i ∈ T, Normal.law (p.choices loc h j ω w (loc i)) ≤
      ENNReal.ofReal (angular p.K p.δ * (p.k:ℝ)^2 * (p.size t / p.size j)^2) := by
  let f := p.suffix h j ω
  let X := fun i => f (center (p.index j) (loc i))
  let Y := fun i => f (p.entryPoint loc j w (loc i))
  let τ := fun i => p.time loc j w (loc i)
  have hsep (u) (hu : u ∈ T) (v) (hv : v ∈ T) (hne : u ≠ v) :
      1/2*p.size j ≤ dist (X u) (X v) := by
    have hs := distinct_centers (n := p.index j) (b := loc u) (b' := loc v)
      fun h => hne (hi hu hv h)
    rw [dist_eq_norm] at hs ⊢
    have hd := hp.suffix_ge hj h ω (center (p.index j) (loc u)) (center (p.index j) (loc v))
    unfold size X f
    linarith only [hs,hd]
  have hb (u) (hu : u ∈ T) : dist (X u) (f (point y)) ≤ 18*p.size t := by
    rw [dist_eq_norm]
    refine (hp.suffix_le hj h ω _ _).trans ?_
    have ht' : ‖center (p.index j) (loc u)-point (loc u)‖ ≤ p.size j := by
      rw [norm_sub_rev]; exact center_near ..
    linarith only [norm_sub_le_norm_sub_add_norm_sub (center (p.index j) (loc u)) (point (loc u))
      (point y),ht',p.antitone ht,point_le (loc u) y,hy u hu]
  have hd (u) (hu : u ∈ T) : ‖Y u-X u‖ ≤ 4*(p.K+6)*p.size j :=
    (hp.suffix_le hj h ω _ _).trans (by linarith only [(he u hu).close])
  have htime (u) (_ : u ∈ T) (v) (_ : v ∈ T) (h : τ u = τ v) : Y u = Y v :=
    congrArg (fun n => f (point (position loc w n))) h
  have hpos : 0 < p.index h := Nat.sub_pos_of_lt (hh'.trans_le (hj.trans hp.le))
  obtain ⟨n,hn'⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  change p.index h = n+1 at hn'
  have hK := hp.large
  have hv : p.size t ≤ 1 * (2:ℝ)^(n+1) := by
    rw [one_mul,← hn']
    exact p.antitone hh
  refine (Normal.count (E := fun u => p.choices loc h j ω w (loc u))
    (hp.partial_variation (hh'.le.trans hj) ω hn') (p.continuous_derivative h ω)
    zero_le_one le_rfl hp.θ_pos hp.θ_small (by norm_num : (0:ℝ) ≤ 64)
    (by linarith : 0 ≤ 4*(p.K+6)) (by norm_num : (0:ℝ) ≤ 18)
    (by norm_num : (0:ℝ) < 1/2) (p.size_pos j) (p.antitone ht)
    hv hsep hb hd htime ?_).trans_eq ?_
  · intro u hu c hc v hv hτ
    rw [← hn']
    exact hp.pass_before hh' hj hf (hn u hu) (hn v hv) (he v hv) hc hτ
  · have hk := hp.long
    have hδ := hp.positive
    unfold angular θ
    congr 1
    field_simp

end Layer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain
end
