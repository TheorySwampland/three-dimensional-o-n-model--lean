module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Layer.Entry

/-! One fresh wave counts the candidate cells in a shell. All transformed centers, entry positions and their temporal order are fixed during this average. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long

open Budget MeasureTheory Filter
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height
open Height.Wave hiding Table
open Height.Experiment
open scoped ENNReal Topology
namespace Layer

variable {p : Layer} {j h t u : ℕ} {b y z : Site} {x : Space}
    {ω : Table} {I : Type} {loc : I → Site} {w : List I}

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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long
end
