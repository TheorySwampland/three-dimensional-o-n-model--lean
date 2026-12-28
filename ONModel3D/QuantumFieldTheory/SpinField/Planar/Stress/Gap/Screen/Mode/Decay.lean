module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Mode.Realize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Mode.Norm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Mode.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Matching
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Resample

/-!
# Removing the close tuples in the two copies of a plane product

The two distances may be chosen separately. Only the cutoff on the
inner copy enters the low-energy projection.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Mode

open Critical NonGaussian MeasureTheory Filter Scaling
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open Insertion.Radial
open scoped Topology InnerProductSpace Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ A C ε δ ρ t : ℝ}
    {F G : Point 2 → Point 2} {φ ψ : Point 2 → ℝ}
    {n : ℕ → ℕ} {m k r d : ℕ}

variable {X Y : Observable} {B : ℝ}

def second (ν : ProbabilityMeasure (SpinConfiguration 2)) (X : Observable) :=
  ∫ σ, |X σ|^2 ∂ν.toMeasure

def observe (δ : ℝ) (P : Poly r) := P.trimMapEval δ id 1

def flip (b : ℕ) (X : Observable) : Observable := fun σ => X (σ ∘ reflect b)

theorem observe_continuous (δ : ℝ) (P : Poly r) : Continuous (observe δ P) :=
  P.continuous_trimMapEval _ _ _

theorem flip_continuous (b : ℕ) (hx : Continuous X) : Continuous (flip b X) :=
  hx.comp (continuous_pi fun i => continuous_apply (reflect b i))

theorem observe_flip (δ : ℝ) (b : ℕ) (P : Poly r) :
    P.trimMapEval δ (reflect b) 1 = flip b (observe δ P) := rfl

theorem second_flip (hν : IsFreeBoundaryState betaChi ν) (b : ℕ)
    (hx : Continuous X) : second ν (flip b X) = second ν X :=
  Shell.integral_flip (X := fun σ => |X σ|^2) hν 2 (2*b) (hx.abs.pow 2).measurable

theorem second_nonneg (ν : ProbabilityMeasure (SpinConfiguration 2)) (X : Observable) :
    0 ≤ second ν X := integral_nonneg fun _ => sq_nonneg _

theorem observe_small (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (d : ℕ) (hC : 0 < C) (he : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ r : ℕ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ b →
      ∀ P : Poly r, P.Bound ν d C → second ν (P.eval - observe δ P) ≤ ε^2 := by
  obtain ⟨b,hb,herr⟩ := trimMap_error hν hS h 18 d hC he
  refine ⟨b,hb,herr.mono fun r hr δ hδ hd P hp => ?_⟩
  have hh := hr δ hδ hd id 1 (Set.injOn_id _) (fun _ hx => (Finset.mem_sdiff.mp hx).1)
    (fun _ _ => by norm_num) (fun x _ y _ => le_mul_of_one_le_left dist_nonneg (by norm_num)) P hp
  rw [P.mapEval_id] at hh
  exact hh

theorem product_small (hx : Continuous X) (hy : Continuous Y)
    (he : 0 < ε) (h₁ : second ν X ≤ ε^2) (h₂ : second ν Y ≤ B) :
    (∫ σ, X σ * Y σ ∂ν.toMeasure) ≤ ε * (1 + B) := by
  have ha : Integrable (fun σ => |X σ|^2) ν.toMeasure :=
    (hx.abs.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hb : Integrable (fun σ => |Y σ|^2) ν.toMeasure :=
    (hy.abs.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hc : Integrable (fun σ => X σ * Y σ) ν.toMeasure :=
    (hx.mul hy).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hle := integral_mono (hc.const_mul (2*ε)) (ha.add (hb.const_mul (ε^2)))
    (fun σ => by
      simp only [Pi.add_apply, sq_abs]
      linarith only [sq_nonneg (X σ - ε*Y σ)])
  rw [integral_const_mul, integral_add' ha (hb.const_mul _), integral_const_mul] at hle
  apply le_of_mul_le_mul_left _ (show 0 < 2*ε by positivity)
  exact hle.trans ((add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (sq_nonneg ε))).trans
    (by nlinarith only [mul_nonneg (sq_nonneg ε) ((second_nonneg _ _).trans h₂), sq_nonneg ε]))

theorem second_chain (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hx : Continuous X) (hy : Continuous Y) :
    second ν Y ≤ 2 * second ν X + 2 * second ν (X - Y) := by
  have hh := Approximation.chain ν (.of_continuous (show Continuous (0:Observable) from
    continuous_const)) (.of_continuous hx) (.of_continuous hy)
  simpa only [Pi.zero_apply, zero_sub, abs_neg, Pi.sub_apply, second] using hh

theorem product_expand (ν : ProbabilityMeasure (SpinConfiguration 2)) {U V : Observable}
    (hx : Continuous X) (hy : Continuous Y) (hu : Continuous U) (hv : Continuous V) :
    (∫ σ, Y σ * X σ ∂ν.toMeasure) =
      (∫ σ, U σ * V σ ∂ν.toMeasure) +
      (∫ σ, (X-U) σ * Y σ ∂ν.toMeasure) + (∫ σ, (Y-V) σ * U σ ∂ν.toMeasure) := by
  have hi (P Q : Observable) (hp : Continuous P) (hq : Continuous Q) :
      Integrable (fun σ => P σ * Q σ) ν.toMeasure :=
    (hp.mul hq).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← integral_add' (hi _ _ hu hv) (hi _ _ (hx.sub hu) hy),
    ← integral_add ((hi _ _ hu hv).add (hi _ _ (hx.sub hu) hy)) (hi _ _ (hy.sub hv) hu)]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

theorem mirror_error (hν : IsFreeBoundaryState betaChi ν)
    (P : Poly r) (b : ℕ) (he : 0 < ε) (he' : ε ≤ 1)
    (h₁ : second ν (P.eval - observe δ P) ≤ ε^2)
    (h₂ : second ν (P.eval - observe ρ P) ≤ ε^2) (hb : second ν P.eval ≤ B) :
    (∫ σ, P.eval σ * P.eval (σ ∘ reflect b) ∂ν.toMeasure) ≤
      (∫ σ, P.trimMapEval δ (reflect b) 1 σ * P.trimMapEval ρ id 1 σ ∂ν.toMeasure) +
      ε * (1+B) + ε * (1 + (2*B + 2)) := by
  have hu := observe_continuous δ P
  have hv := observe_continuous ρ P
  rw [observe_flip]
  refine (product_expand ν (flip_continuous b P.continuous) P.continuous
    (flip_continuous b hu) hv).trans_le ?_
  have h₃ : second ν (flip b P.eval - flip b (observe δ P)) ≤ ε^2 :=
    (second_flip hν b (P.continuous.sub hu)).trans_le h₁
  have h₄ : second ν (flip b (observe δ P)) ≤ 2*B + 2 := by
    rw [second_flip hν b hu]
    exact (second_chain ν P.continuous hu).trans (by
      nlinarith only [h₁,hb,he,he',pow_le_pow_left₀ he.le he' 2])
  exact add_le_add (add_le_add le_rfl (product_small
    ((flip_continuous b P.continuous).sub (flip_continuous b hu)) P.continuous he h₃ hb))
    (product_small (P.continuous.sub hv) (flip_continuous b hu) he h₂ h₄)

variable {h : ℝ} {b : ℕ → ℕ}

open Multiple.Expansion (orthogonal_decay)

variable [FiniteDimensional ℝ (low K Δ)]

theorem high_decay (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (ho : BoundedOrbit (magneticExtension K) Δ)
    (ht : UnitRadius t) {u v : Hilbert K Δ} (hp : project K Δ v = 0)
    (hu : ‖u‖^2 ≤ B + 1) (hv : ‖v‖^2 ≤ B + 1) :
    ⟪u, flow (magneticExtension K) Δ t v⟫_ℝ ≤ t^24 * (B + 1) := by
  have hh := orthogonal_decay hc ho (by norm_num : (0:ℝ) ≤ 24) ht
    ((Submodule.orthogonalProjectionOnto_eq_zero_iff (K := low K Δ)).mp hp)
  rw [Real.rpow_ofNat] at hh
  refine ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
    ((mul_le_mul_of_nonneg_left hh (norm_nonneg u)).trans ?_)
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht.1.le _)
  nlinarith only [hu,hv,sq_nonneg (‖u‖-‖v‖)]

def bound (B : ℝ) := (128:ℝ)^12 * Real.sqrt (5*B + 6)

def output (K : Kernel 2) (Δ : ℝ) (z : Spacing → Spacing) (h δ : ℝ) :=
  table (r := r) K Δ (Transport.outer 64 h) (Transport.outerWeight Δ 64 h) z δ

theorem mirror_of_agreement (hν : IsFreeBoundaryState betaChi ν)
    (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (ho : BoundedOrbit (magneticExtension K) Δ) (hh : 128 ≤ h)
    {a : ℕ} {P : Poly r}
    (hb : second ν P.eval ≤ B) (he : 0 < ε) (he' : ε ≤ (64/h)^24)
    (hp : project K Δ (input K Δ z ρ P) = 0)
    (hi : ‖input K Δ z ρ P‖^2 ≤ B + 1) (hu : ‖output K Δ z h δ P‖^2 ≤ B + 1)
    (hi' : second ν (P.eval - observe ρ P) ≤ ε^2)
    (hu' : second ν (P.eval - observe δ P) ≤ ε^2)
    (hd : |defect ν (flow (magneticExtension K) Δ (64/h))
        (P.trimMapEval δ (reflect a) 1) (output K Δ z h δ P)
        (P.trimMapEval ρ id 1) (input K Δ z ρ P)| ≤ ε) :
    Shell.mirror ν P.eval a ≤ (64/h)^12 * Real.sqrt (5*B + 6) := by
  have hb' := (second_nonneg ν P.eval).trans hb
  have ht := unit_ratio hh
  have he₁ := he'.trans (pow_le_one₀ ht.1.le ht.2)
  have hm := mirror_error hν P a he he₁ hu' hi' hb
  have hdec := high_decay hc ho ht hp hu hi
  have hv := (abs_le.mp hd).2
  unfold defect at hv
  rw [Shell.mirror, Real.sqrt_le_iff]
  refine ⟨mul_nonneg (pow_nonneg ht.1.le _) (Real.sqrt_nonneg _), ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul]
  refine hm.trans ?_
  norm_num only [Nat.reduceMul]
  nlinarith only [hv,hdec,he',mul_le_mul_of_nonneg_right he' hb',
    mul_nonneg (pow_nonneg ht.1.le 24) hb']

theorem rate_of_mirror (hh : 128 ≤ h) (hr : 0 < r) {a : ℕ}
    (ha : (a:ℝ)/r ≤ 2*h) {q : ℝ}
    (hq : q ≤ (64/h)^12 * Real.sqrt (5*B + 6)) :
    (a:ℝ)^12 * q ≤ bound B * (r:ℝ)^12 := by
  have ht := unit_ratio hh
  have hh' : 0 < h := by linarith
  have hx : (a:ℝ) * (64/h) ≤ 128 * r := by
    rw [← mul_div_assoc, div_le_iff₀ hh']
    linarith only [(div_le_iff₀ (Nat.cast_pos.mpr hr : 0 < (r:ℝ))).mp ha,
      show h * ↑r = (r:ℝ) * h from mul_comm ..]
  refine (mul_le_mul_of_nonneg_left hq (by positivity)).trans ?_
  rw [← mul_assoc, ← mul_pow, bound, mul_right_comm (128^12:ℝ), ← mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) ht.1.le) hx _) (Real.sqrt_nonneg _)

theorem moving_decay (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    {H : ℝ} (hH : 128 ≤ H) (hn : Tendsto n atTop atTop)
    (hb : Tendsto (fun j => (b j:ℝ) / n j) atTop (𝓝 H))
    (d : ℕ) (hC : 0 < C) (hρ : 0 < ρ)
    (he : 0 < ε) (he' : ε ≤ (64/H)^24) (B : ℝ) :
    ∀ᶠ j in atTop, ∀ P : Poly (n j), P.Bound ν d C → second ν P.eval ≤ B →
      project K Δ (input K Δ z ρ P) = 0 →
      ‖input K Δ z ρ P‖^2 ≤ B + 1 →
      second ν (P.eval - observe ρ P) ≤ ε^2 →
      (b j:ℝ)^12 * Shell.mirror ν P.eval (b j) ≤ bound B * (n j:ℝ)^12 := by
  have hc := magneticExtension_conformal hν hS h
  have ho := boundedOrbit hν hS h
    (fun m l x _ => congrFun (magneticExtension_spin K m l) x) hc
  have hf := outer_model (magnetic_conformal hc) hH
  have hg := inner_model (magnetic_conformal hc)
  obtain ⟨δ₁,hδ₁,h₁⟩ := hf.square hν hS h d hC one_pos
  obtain ⟨δ₂,hδ₂,h₂⟩ := observe_small hν hS h d hC he
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hcmp := (reflected_rule hc ho hH).agreement hν hS h hf hg (tracks_reflect hn hb)
    (tracks_id n) hn hδ hρ
  filter_upwards [hn.eventually (eventually_gt_atTop 0), hn.eventually (h₁ δ hδ (min_le_left ..)),
    hn.eventually h₂, hcmp.tables hν hS h hn d hC he,
    hb.eventually_le_const (by linarith : H < 2*H)]
    with j hr hsize htr hpair ht P hp h₂' hv hsize' he₁
  have hu : ‖output K Δ z H δ P‖^2 ≤ B + 1 :=
    (hsize P hp).trans (add_le_add h₂' le_rfl)
  exact rate_of_mirror hH hr ht (mirror_of_agreement hν hc ho hH h₂' he he' hv hsize' hu
    he₁ (htr δ hδ (min_le_right ..) P hp) (hpair P P hp hp))

theorem uniform_decay (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (d : ℕ) (hC : 0 < C) (B : ℝ) {N : ℕ} (hN : 128 ≤ N) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ → ∀ᶠ r : ℕ in atTop,
      ∀ P : Poly r, P.Bound ν d C → second ν P.eval ≤ B →
      project K Δ (input K Δ z ρ P) = 0 →
      ∀ a : ℕ, 128*r ≤ a → a ≤ N*r →
      (a:ℝ)^12 * Shell.mirror ν P.eval a ≤ bound B * (r:ℝ)^12 := by
  have hc := magneticExtension_conformal hν hS h
  have hi := inner_model (magnetic_conformal hc)
  have hn' : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
  let e : ℝ := (64 / (N:ℝ))^24
  have he : 0 < e := pow_pos (by positivity) _
  obtain ⟨ρ₁,hρ₁,h₁⟩ := hi.square hν hS h d hC one_pos
  obtain ⟨ρ₂,hρ₂,h₂⟩ := observe_small hν hS h d hC he
  refine ⟨min ρ₁ ρ₂,lt_min hρ₁ hρ₂,?_⟩
  intro ρ hρ hle
  by_contra! hfail
  have hrow (i : ℕ) : ∃ r : ℕ, i ≤ r ∧ 0 < r ∧ ∃ (P : Poly r) (a : ℕ),
      P.Bound ν d C ∧ second ν P.eval ≤ B ∧ project K Δ (input K Δ z ρ P) = 0 ∧
      (a:ℝ)/r ∈ Set.Icc 128 (N:ℝ) ∧ bound B * (r:ℝ)^12 < (a:ℝ)^12 * Shell.mirror ν P.eval a := by
    obtain ⟨r,⟨P,hp,hb,hv,a,ha,hna,hbad⟩,hr,hr'⟩ :=
      (hfail.and_eventually ((eventually_ge_atTop i).and (eventually_gt_atTop 0))).exists
    have hpos : 0 < (r:ℝ) := Nat.cast_pos.mpr hr'
    refine ⟨r,hr,hr',P,a,hp,hb,hv,⟨(le_div_iff₀ hpos).mpr ?_,(div_le_iff₀ hpos).mpr ?_⟩,hbad⟩
    · exact_mod_cast ha
    · exact_mod_cast hna
  choose n hn hn₀ P b hp hb hv ha he₀ using hrow
  obtain ⟨H,hH,τ,hτ,hl⟩ := isCompact_Icc.tendsto_subseq
    (x := fun j => (b j:ℝ) / n j) ha
  have hg : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  have he' : e ≤ (64/H)^24 :=
    pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (by norm_num)
      (by linarith [hH.1]) hH.2) _
  have hd := moving_decay hν hS h hH.1 (hg.comp hτ.tendsto_atTop)
    (b := b ∘ τ) hl d hC hρ he he' B
  obtain ⟨j,hj,hh₁,hh₂⟩ := (hd.and ((hg.comp hτ.tendsto_atTop).eventually
    ((h₁ ρ hρ (hle.trans (min_le_left ..))).and h₂))).exists
  exact (he₀ (τ j)).not_ge (hj (P (τ j)) (hp _) (hb _) (hv _)
    ((hh₁ _ (hp _)).trans (add_le_add (hb _) le_rfl))
    (hh₂ ρ hρ (hle.trans (min_le_right ..)) _ (hp _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Mode
end
