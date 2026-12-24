module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local.Grain
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Order

/-! Two marks in close cells carry little time at arrival states once the cells are small. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local

open MeasureTheory Filter Set QFTInfra.Foundation Threshold Relative Bridge Bridge.Prediction
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
open Relative.Probe (frame frame_mem lifted_points)
open Bridge.Chain.Marks (lag measurable_lag)
open Bridge.Chain.Local (tent tent_nonneg tent_le tent_support tent_continuous tent_sum nears nears_sum part_square)
open NearLeg (width)
open Harmonic (Limit.Joint)
open Qualification (amplitude amplitude_pos)
open Height.Wave (Space)
open State
open scoped Topology ENNReal
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η α p ρ ρ₁ C₁ : ℝ} {M m j L : ℕ} {v : ℕ → ℕ} {𝒰 : Ultrafilter ℕ}
  {S : ℕ → Arrival} {κ f φ : Space → ℝ}


/-- The part of a window in one cell of side 2⁻ʲ. -/
def cell (j : ℕ) (φ : Space → ℝ) (z : Site) (x : Space) : ℝ := φ x*tent j z x.ofLp

theorem cell_window (hφ : Window φ ρ) (j : ℕ) (z : Site) : Window (cell j φ z) ρ :=
  Order.Window.mul hφ (tent_continuous.comp (PiLp.continuous_ofLp 2 _)) fun _ => tent_nonneg

theorem cell_le (hφ : ∀ x, 0 ≤ φ x) (j : ℕ) (z : Site) (x : Space) : cell j φ z x ≤ φ x := mul_le_of_le_one_right (hφ x) tent_le

theorem cell_sum (hφ : Window φ ρ) (hL : ρ ≤ L) (j : ℕ) (x : Space) : ∑ z ∈ box (L*2^j), cell j φ z x = φ x := by
  simp only [cell,← Finset.mul_sum]
  by_cases hx : ‖x‖ ≤ ρ
  · rw [tent_sum ((flat_le x).trans (hx.trans hL)),mul_one]
  · rw [hφ.outside x (not_le.mp hx),zero_mul]

theorem two_orders {K : Type*} (a b : K) (F : List K → ℝ≥0∞) : ([a,b].permutations.map F).sum = F [a,b]+F [b,a] := by
  rw [((List.permutations_perm_permutations' [a,b]).map F).sum_eq]
  simp [List.permutations',List.permutations'Aux]

theorem final_finset {I E : Type} {T : Type*} [Fintype I] [DecidableEq I] [Fintype E] (g : Bridge.Graph I E) {σ τ : I → ℝ≥0∞} {q : I → ℝ}
    {l : List (I → ℝ≥0∞)} (A : Finset T) {X : T → Reading I} (hX : ∀ t, Measurable (X t)) :
    final g σ l τ (fun r => ∑ t ∈ A, X t r) q = ∑ t ∈ A, final g σ l τ (X t) q := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    have h := final_scale g (σ := σ) (l := l) (τ := τ) (q := q) (X := fun _ => 0) measurable_const 0
    simpa only [Finset.sum_empty,zero_mul] using h
  | insert t A ht ih =>
    simp only [Finset.sum_insert ht]
    rw [final_add g (hX t) _,ih]

/-- Close pairs of cells are paid by a level, by moments of the full time, and by one high moment of every cell. -/
theorem near_load (N : Medium) (σ : N.I → ℝ≥0∞) (f : Space → ℝ) (hφ : Window φ ρ₁) (hL : ρ₁ ≤ L) (j m : ℕ) {θ c : ℝ} (hθ : 0 < θ) (hc : 0 < c) :
    ∑ z ∈ nears L j, N.read σ [cell j φ z.1,cell j φ z.2] f ≤
      ENNReal.ofReal (343*θ)*(final N.graph σ [] (N.raw f) (fun _ => 1) N.q+final N.graph σ [] (N.raw f) (fun r => lag (N.mark φ) N.q r^2) N.q)+
      ENNReal.ofReal (343*c)*(final N.graph σ [] (N.raw f) (fun _ => 1) N.q+final N.graph σ [] (N.raw f) (fun r => lag (N.mark φ) N.q r^6) N.q)+
      ENNReal.ofReal (343/(4*c*θ^m))*∑ z ∈ box (L*2^j), final N.graph σ [] (N.raw f) (fun r => lag (N.mark (cell j φ z)) N.q r^m) N.q := by
  have hq := N.nonneg
  have ml (z : Site) : Measurable (lag (N.mark (cell j φ z)) N.q) := measurable_lag _ _
  have mD : Measurable (lag (N.mark φ) N.q) := measurable_lag _ _
  have h₁ (z : Site × Site) : N.read σ [cell j φ z.1,cell j φ z.2] f ≤
      final N.graph σ [] (N.raw f) (fun r => lag (N.mark (cell j φ z.1)) N.q r*lag (N.mark (cell j φ z.2)) N.q r) N.q := by
    have h := final_total N.graph (σ := σ) (τ := N.raw f) hq [N.mark (cell j φ z.1),N.mark (cell j φ z.2)]
    rw [two_orders] at h
    have e : tally [N.mark (cell j φ z.1),N.mark (cell j φ z.2)] N.q =
        fun r => lag (N.mark (cell j φ z.1)) N.q r*lag (N.mark (cell j φ z.2)) N.q r := by
      funext r
      simp [tally]
    rw [e] at h
    rw [h]
    exact le_self_add
  refine (Finset.sum_le_sum fun z _ => h₁ z).trans ?_
  rw [← final_finset N.graph (nears L j) (X := fun z r => lag (N.mark (cell j φ z.1)) N.q r*lag (N.mark (cell j φ z.2)) N.q r)
    fun z => (ml z.1).mul (ml z.2)]
  have fin (w : N.I → ℝ≥0∞) (hw : ∀ i, w i ≠ ⊤) (r : N.I → ℝ) : lag w N.q r ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ => ENNReal.mul_ne_top (hw i) ENNReal.ofReal_ne_top
  have point (r : N.I → ℝ) : ∑ z ∈ nears L j, lag (N.mark (cell j φ z.1)) N.q r*lag (N.mark (cell j φ z.2)) N.q r ≤
      (ENNReal.ofReal (343*θ)*(1+lag (N.mark φ) N.q r^2)+ENNReal.ofReal (343*c)*(1+lag (N.mark φ) N.q r^6))+
        ENNReal.ofReal (343/(4*c*θ^m))*∑ z ∈ box (L*2^j), lag (N.mark (cell j φ z)) N.q r^m := by
    let F (z : Site) : ℝ := (lag (N.mark (cell j φ z)) N.q r).toReal
    let D : ℝ := (lag (N.mark φ) N.q r).toReal
    have eF (z : Site) : lag (N.mark (cell j φ z)) N.q r = ENNReal.ofReal (F z) := (ENNReal.ofReal_toReal (fin _ (fun _ => ENNReal.ofReal_ne_top) r)).symm
    have eD : lag (N.mark φ) N.q r = ENNReal.ofReal D := (ENNReal.ofReal_toReal (fin _ (fun _ => ENNReal.ofReal_ne_top) r)).symm
    have hF (z : Site) : 0 ≤ F z := ENNReal.toReal_nonneg
    have hD : 0 ≤ D := ENNReal.toReal_nonneg
    have hs : ∑ z ∈ box (L*2^j), F z = D := by
      have h : ∑ z ∈ box (L*2^j), lag (N.mark (cell j φ z)) N.q r = lag (N.mark φ) N.q r := by
        simp only [lag,mark_sum N (box (L*2^j)) (fun z x => (cell_window hφ j z).nonneg x) (cell_sum hφ hL j),Finset.sum_mul]
        exact Finset.sum_comm
      change ∑ z ∈ box (L*2^j), (lag (N.mark (cell j φ z)) N.q r).toReal = _
      rw [← ENNReal.toReal_sum fun z _ => fin (N.mark (cell j φ z)) (fun _ => ENNReal.ofReal_ne_top) r,h]
    have h₂ := part_square (box (L*2^j)) (f := F) (fun z _ => hF z) (A := 1) zero_le_one hθ hc hs m
    have h₃ := nears_sum (L := L) (j := j) F
    rw [one_mul,one_pow,one_pow] at h₂
    have h₄ : ∑ z ∈ nears L j, F z.1*F z.2 ≤ (343*θ*(1+D^2)+343*c*(1+D^6))+343/(4*c*θ^m)*∑ z ∈ box (L*2^j), F z^m := by
      refine h₃.trans ((mul_le_mul_of_nonneg_left h₂ (by norm_num)).trans_eq ?_)
      ring
    have hS : 0 ≤ ∑ z ∈ box (L*2^j), F z^m := Finset.sum_nonneg fun z _ => pow_nonneg (hF z) m
    simp only [eF,eD]
    have a₁ : ∑ z ∈ nears L j, ENNReal.ofReal (F z.1)*ENNReal.ofReal (F z.2) = ENNReal.ofReal (∑ z ∈ nears L j, F z.1*F z.2) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun z _ => mul_nonneg (hF _) (hF _)]
      exact Finset.sum_congr rfl fun z _ => (ENNReal.ofReal_mul (hF _)).symm
    have a₂ : ∑ z ∈ box (L*2^j), ENNReal.ofReal (F z)^m = ENNReal.ofReal (∑ z ∈ box (L*2^j), F z^m) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun z _ => pow_nonneg (hF _) m]
      exact Finset.sum_congr rfl fun z _ => (ENNReal.ofReal_pow (hF _) m).symm
    have a₃ (k : ℕ) : 1+ENNReal.ofReal D^k = ENNReal.ofReal (1+D^k) := by
      rw [ENNReal.ofReal_add zero_le_one (pow_nonneg hD k),ENNReal.ofReal_one,ENNReal.ofReal_pow hD]
    rw [a₁,a₂,a₃,a₃,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal h₄
  refine (final_mono N.graph hq fun r _ _ => point r).trans_eq ?_
  have k₁ : Measurable fun r : N.I → ℝ => 1+lag (N.mark φ) N.q r^2 := measurable_const.add (mD.pow_const 2)
  have k₂ : Measurable fun r : N.I → ℝ => 1+lag (N.mark φ) N.q r^6 := measurable_const.add (mD.pow_const 6)
  rw [final_add N.graph (X := fun r => ENNReal.ofReal (343*θ)*(1+lag (N.mark φ) N.q r^2)+ENNReal.ofReal (343*c)*(1+lag (N.mark φ) N.q r^6))
      ((k₁.const_mul _).add (k₂.const_mul _)) _,final_add N.graph (k₁.const_mul _) _,final_scale N.graph k₁,final_scale N.graph k₂,
    final_scale N.graph (Finset.measurable_sum _ fun z _ => (ml z).pow_const m),
    final_finset N.graph (box (L*2^j)) (X := fun z r => lag (N.mark (cell j φ z)) N.q r^m) fun z => (ml z).pow_const m,
    final_add N.graph (X := fun _ => 1) measurable_const _,final_add N.graph (X := fun _ => 1) measurable_const _]

/-- The lattice cell which contains the support of one part of a window. -/
def corner (o z : Site) (g : ℕ) : Site := fun i => o i+2^g*(z i-1)

theorem cell_inside {o z : Site} {g k : ℕ} {x : Site} (h : cell (k+1) φ z (place (g+(k+1)) o x) ≠ 0) : x ∈ block (corner o z g) (g+1) := by
  rw [block,Encounter.mem_cube]
  intro i
  have h₁ := tent_support (right_ne_zero_of_mul h) i
  have e : (2:ℝ)^(k+1)*(place (g+(k+1)) o x).ofLp i-z i = (((x i:ℝ)-o i)-z i*2^g)/2^g := by
    rw [State.Arrival.place_flat,pow_add]
    push_cast [Pi.sub_apply]
    field_simp
    ring
  rw [e,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^g),div_lt_iff₀ (by positivity),one_mul] at h₁
  have h₂ : |(x i-o i)-z i*2^g| < (2:ℤ)^g := by exact_mod_cast h₁
  obtain ⟨h₃,h₄⟩ := abs_lt.mp h₂
  have e₂ : ((2^(g+1):ℕ):ℤ) = 2*2^g := by push_cast; ring
  change o i+2^g*(z i-1) ≤ x i ∧ x i < o i+2^g*(z i-1)+((2^(g+1):ℕ):ℤ)
  rw [e₂]
  exact ⟨by linarith only [h₃],by linarith only [h₄]⟩

theorem corner_near {o z : Site} {g k : ℕ} {x₀ : Space} (hφ : Window φ ρ₁) (h₀ : cell (k+1) φ z x₀ ≠ 0) (hk : 4/(2:ℝ)^(k+1) ≤ ρ-ρ₁)
    {x : Site} (hx : x ∈ block (corner o z g) (g+1)) : ‖place (g+(k+1)) o x‖ ≤ ρ := by
  have hx₀ : ‖x₀‖ ≤ ρ₁ := by
    by_contra hn
    exact left_ne_zero_of_mul h₀ (hφ.outside x₀ (not_le.mp hn))
  have hp : (0:ℝ) < 2^(k+1) := by positivity
  have hc : ‖(place (g+(k+1)) o x-x₀).ofLp‖ ≤ 2/(2:ℝ)^(k+1) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    have h₁ := abs_lt.mp (tent_support (right_ne_zero_of_mul h₀) i)
    rw [block,Encounter.mem_cube] at hx
    obtain ⟨h₂,h₃⟩ := hx i
    have e₂ : ((2^(g+1):ℕ):ℤ) = 2*2^g := by push_cast; ring
    change o i+2^g*(z i-1) ≤ x i at h₂
    change x i < o i+2^g*(z i-1)+((2^(g+1):ℕ):ℤ) at h₃
    rw [e₂] at h₃
    have h₄ : (o i:ℝ)+2^g*(z i-1) ≤ x i := by exact_mod_cast h₂
    have h₅ : (x i:ℝ) < o i+2^g*(z i-1)+2*2^g := by exact_mod_cast h₃
    have e : (place (g+(k+1)) o x-x₀).ofLp i = ((((x i:ℝ)-o i)-z i*2^g)/2^g+(z i-2^(k+1)*x₀.ofLp i))/2^(k+1) := by
      change (place (g+(k+1)) o x) i-x₀ i = _
      rw [State.Arrival.place_flat,pow_add]
      push_cast [Pi.sub_apply]
      field_simp
      ring
    rw [e,Real.norm_eq_abs,abs_div,abs_of_pos hp]
    refine div_le_div_of_nonneg_right (abs_le.mpr ?_) hp.le
    have hg : (0:ℝ) < 2^g := by positivity
    have h₆ : -1 ≤ (((x i:ℝ)-o i)-z i*2^g)/2^g := by rw [le_div_iff₀ hg]; linarith only [h₄]
    have h₇ : (((x i:ℝ)-o i)-z i*2^g)/2^g ≤ 1 := by rw [div_le_iff₀ hg]; linarith only [h₅]
    exact ⟨by linarith only [h₁.2,h₆],by linarith only [h₁.1,h₇]⟩
  have h₁ := (le_flat (place (g+(k+1)) o x-x₀)).trans (mul_le_mul_of_nonneg_left hc zero_le_two)
  have h₂ := norm_sub_norm_le (place (g+(k+1)) o x) x₀
  have e : 2*(2/(2:ℝ)^(k+1)) = 4/2^(k+1) := by ring
  rw [e] at h₁
  linarith only [h₁,h₂,hk,hx₀]

theorem near_frame {o x : Site} {n : ℕ} (hρ : ρ < 16) (h : ‖place n o x‖ ≤ ρ) : x ∈ frame o n := by
  refine frame_mem.mpr fun i => ?_
  have hp : (0:ℝ) < 2^n := by positivity
  have h₁ := (PiLp.norm_apply_le (place n o x) i).trans h
  rw [State.Arrival.place_flat,Real.norm_eq_abs,abs_div,abs_of_pos hp,div_le_iff₀ hp] at h₁
  have h₂ : |(((x-o) i:ℤ):ℝ)| < 16*2^n := h₁.trans_lt (mul_lt_mul_of_pos_right hρ hp)
  have h₃ : |x i-o i| < 16*2^n := by exact_mod_cast h₂
  obtain ⟨h₄,h₅⟩ := abs_lt.mp h₃
  push_cast
  exact ⟨h₄.le,h₅⟩

/-- Two marks in close cells carry little time once the cells are small. -/
theorem close_cells (hj : Limit.Joint ν η atTop v) (hη : 0 ≤ η) (h𝒰 : (𝒰:Filter ℕ) ≤ atTop) (hp : 0 ≤ p) (hp' : p < 3) (hM : 16 ≤ M)
    (hS : ∀ i, (S i).Ready M (v i)) (hpr : ∀ i, Pristine ν (S i).q ((S i).panel (v i))) (hC₁ : 0 ≤ C₁)
    (hw : ∀ᶠ i in (𝒰:Filter ℕ), width ν p (v i) ≤ C₁*amplitude ν (2^(v i))) (hκ : Window κ ρ) (hf : Window f ρ) (hφ : Window φ ρ₁)
    (hρ : ρ₁ < ρ) (hρ' : ρ < 16) (hL : ρ₁ ≤ L)
    (hσ : Start 𝒰 (media hj.free v S fun i => (hS i).intact.nonneg) ρ fun i => (media hj.free v S (fun i => (hS i).intact.nonneg) i).spot κ)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) : ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ᶠ i in (𝒰:Filter ℕ), ∑ z ∈ nears L j,
      (media hj.free v S (fun i => (hS i).intact.nonneg) i).read ((media hj.free v S (fun i => (hS i).intact.nonneg) i).spot κ)
        [cell j φ z.1,cell j φ z.2] f ≤ ε := by
  have hν := hj.free
  let N := media hν v S fun i => (hS i).intact.nonneg
  obtain ⟨m,C,hm,hg,hC,hgrain⟩ := state_grain hν hp hp'
  obtain ⟨K,hK,hφK⟩ := Order.Window.bounded hφ
  obtain ⟨F,hF,hfF⟩ := Order.Window.bounded hf
  have hφ' : Window φ ρ := Order.Window.mono hφ hρ.le
  -- the local legs are bounded
  have hmass := (Harmonic.Volume.unit_mass hj hη).mono_left h𝒰
  let D := |Harmonic.Volume.mass ν atTop v 1|+1
  obtain ⟨K₂,hK₂⟩ := Calm.state_upper (M := M) hν hp hp' hρ' hC₁ hκ hκ D
  let K₁ := max K₂ 0
  -- the moments of the full time
  obtain ⟨T₀,t₀,h₀⟩ := hσ.total (l := []) (fun _ h => absurd h List.not_mem_nil) hf
  obtain ⟨T₂,t₂,h₂⟩ := hσ.total (l := [φ,φ]) (fun ψ h => by simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at h; rwa [h]) hf
  obtain ⟨T₆,t₆,h₆⟩ := hσ.total (l := [φ,φ,φ,φ,φ,φ]) (fun ψ h => by simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at h; rwa [h]) hf
  obtain ⟨e,he,hee⟩ : ∃ e : ℝ, 0 < e ∧ ENNReal.ofReal e+ENNReal.ofReal e+ENNReal.ofReal e ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl | ht
    · exact ⟨1,one_pos,le_top⟩
    · have h := ENNReal.toReal_pos hε ht
      refine ⟨ε.toReal/3,by positivity,?_⟩
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine (ENNReal.ofReal_le_ofReal (le_of_eq (by ring))).trans (ENNReal.ofReal_toReal ht).le
  let B := (T₀+T₂+T₆).toReal+1
  have hB : 0 < B := by positivity
  have hTB : T₀+T₂+T₆ ≤ ENNReal.ofReal B := by
    refine (ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨t₀,t₂⟩,t₆⟩)).ge.trans (ENNReal.ofReal_le_ofReal ?_)
    exact le_add_of_nonneg_right zero_le_one
  let θ := e/(343*B)
  have hθ : 0 < θ := by positivity
  have hθB : ENNReal.ofReal (343*θ)*ENNReal.ofReal B = ENNReal.ofReal e := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [θ]
    field_simp
  let A := 343/(4*θ*θ^m)
  have hA : 0 < A := by positivity
  let B₀ := 32^3*F*(C*K₁)*(K*C₁)^m
  have hB₀ : 0 ≤ B₀ := by positivity
  let y := 3-(3-p)*m
  let ϑ := (2:ℝ)^y
  have hϑ₀ : 0 ≤ ϑ := by positivity
  have hϑ : ϑ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by simp only [y]; linarith only [hg])
  obtain ⟨k₀,hk₀⟩ := (Metric.tendsto_atTop.mp ((tendsto_pow_atTop_nhds_zero_of_lt_one hϑ₀ hϑ).const_mul ((4*(L:ℝ)+1)^3*B₀))) (e/A) (by positivity)
  obtain ⟨k₁,hk₁⟩ : ∃ k₁ : ℕ, ∀ k ≥ k₁, 4/(2:ℝ)^(k+1) ≤ ρ-ρ₁ := by
    obtain ⟨k₁,hk⟩ := exists_nat_gt (4/(ρ-ρ₁))
    have hd : 0 < ρ-ρ₁ := sub_pos.mpr hρ
    refine ⟨k₁,fun k hkk => ?_⟩
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hd] at hk
    have h₁ : (k₁:ℝ) ≤ 2^(k+1) := by
      have : k₁ < 2^(k+1) := (hkk.trans (Nat.le_succ k)).trans_lt Nat.lt_two_pow_self
      exact_mod_cast this.le
    have := mul_le_mul_of_nonneg_right h₁ hd.le
    linarith only [hk,this]
  refine ⟨max k₀ k₁+1,fun j hjj => ?_⟩
  obtain ⟨k,rfl⟩ : ∃ k, j = k+1 := ⟨j-1,by omega⟩
  have hk := hk₀ k (by omega)
  rw [mul_zero,Real.dist_eq,sub_zero] at hk
  have hkk := hk₁ k (by omega)
  filter_upwards [hw,hmass.eventually (gt_mem_nhds (lt_of_le_of_lt (le_abs_self _) (lt_add_one _))),h₀,h₂,h₆,
    h𝒰 (hj.grows.eventually (eventually_ge_atTop (k+1)))] with i i₁ i₂ i₃ i₄ i₅ i₆
  have hbox : boxSum ν (2^(v i)) ≤ D*(((2:ℝ)^(v i))^3*axial ν (2^(v i))) :=
    ((div_lt_iff₀ (mul_pos (by positivity) (Harmonic.Pair.positive hν .magnetic _))).mp i₂).le
  obtain ⟨g,hgv⟩ : ∃ g, v i = g+(k+1) := ⟨v i-(k+1),by omega⟩
  have hst := hS i
  have cellbound (z : Site) : final (N i).graph ((N i).spot κ) [] ((N i).raw f) (fun r => lag ((N i).mark (cell (k+1) φ z)) (N i).q r^m) (N i).q ≤
      ENNReal.ofReal (B₀*(((2:ℝ)^k)^(-(3-p)))^m) := by
    by_cases hz : ∀ x, cell (k+1) φ z x = 0
    · have hz' : cell (k+1) φ z = fun _ => 0 := funext hz
      have hl (r : (N i).I → ℝ) : lag ((N i).mark (cell (k+1) φ z)) (N i).q r^m = 0 := by
        rw [hz',mark_zero]
        simp only [lag,zero_mul,Finset.sum_const_zero]
        exact zero_pow (by omega)
      simp only [hl]
      have h := final_scale (N i).graph (σ := (N i).spot κ) (l := []) (τ := (N i).raw f) (q := (N i).q) (X := fun _ => 0) measurable_const 0
      simp only [zero_mul] at h
      rw [h]
      exact zero_le
    obtain ⟨x₀,hx₀⟩ := not_forall.mp hz
    have near (x : Site) (hx : x ∈ block (corner (S i).o z g) (g+1)) : ‖place (v i) (S i).o x‖ ≤ ρ := by
      rw [hgv]
      exact corner_near hφ hx₀ hkk hx
    have hfr : block (corner (S i).o z g) (g+1) ⊆ frame (S i).o (v i) := fun x hx => near_frame hρ' (near x hx)
    refine cell_power (l := g+1) (k := k) (o' := corner (S i).o z g) hν hM hρ' hst hC hK.le (le_max_right _ _) hF.le i₁ (by omega)
      (fun a b hb => hgrain (o := Relative.Probe.base (S i).o (v i)) hst.intact.origin hst.intact.nonneg hst.intact.upper (hpr i)
        (lifted_points (Calm.panel_inside hst hM)) hfr a b hb) hκ hf hfF
      (fun x => (cell_le hφ.nonneg _ _ x).trans (hφK x)) (fun x hx => ?_) fun y hy => ?_
    · rw [hgv] at hx
      exact cell_inside hx
    · have hy' : y ∈ (medium hν (v i) (S i) hst.intact.nonneg).within ρ :=
        (Medium.mem_within _).mpr (near y.val ((mem_observedSites _ _ _).mp hy))
      have h₁ := hK₂ (S i) (v i) hst i₁ hbox y hy'
      have h₂ := (medium hν (v i) (S i) hst.intact.nonneg).two_nonneg hst.intact.nonneg hκ.nonneg hκ.nonneg y
      exact (by linarith only [h₁,h₂] : _ ≤ K₂).trans (le_max_left _ _)
  have hsum : ∑ z ∈ box (L*2^(k+1)), final (N i).graph ((N i).spot κ) [] ((N i).raw f) (fun r => lag ((N i).mark (cell (k+1) φ z)) (N i).q r^m) (N i).q ≤
      ENNReal.ofReal (e/A) := by
    refine (Finset.sum_le_sum fun z _ => cellbound z).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ ((le_abs_self _).trans hk.le))
    have hcount : ((box (L*2^(k+1))).card:ℝ) ≤ (4*(L:ℝ)+1)^3*((2:ℝ)^k)^3 := by
      rw [StatisticalMechanics.PhaseDiagram.Pressure.box_card]
      push_cast
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ 3
      have : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
      rw [pow_succ]
      linarith only [this]
    have hr : ((2:ℝ)^k)^3*(((2:ℝ)^k)^(-(3-p)))^m = ϑ^k := by
      have hb : (0:ℝ) ≤ 2 := by norm_num
      rw [← Real.rpow_natCast (2:ℝ) k,← Real.rpow_mul hb,← Real.rpow_natCast _ 3,← Real.rpow_mul hb,
        ← Real.rpow_natCast _ m,← Real.rpow_mul hb,← Real.rpow_add (by norm_num),← Real.rpow_natCast _ k,
        ← Real.rpow_mul hb]
      congr 1
      push_cast
      ring
    refine (mul_le_mul_of_nonneg_right hcount (by positivity)).trans_eq ?_
    rw [← hr]
    ring
  have n₀ : final (N i).graph ((N i).spot κ) [] ((N i).raw f) (fun _ => 1) (N i).q ≤ T₀ := by
    refine le_trans (le_of_eq ?_) i₃
    congr 1
  have n₂ : final (N i).graph ((N i).spot κ) [] ((N i).raw f) (fun r => lag ((N i).mark φ) (N i).q r^2) (N i).q ≤ T₂ := by
    refine le_trans (le_of_eq ?_) i₄
    congr 1
    funext r
    simp only [tally,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]
    ring
  have n₆ : final (N i).graph ((N i).spot κ) [] ((N i).raw f) (fun r => lag ((N i).mark φ) (N i).q r^6) (N i).q ≤ T₆ := by
    refine le_trans (le_of_eq ?_) i₅
    congr 1
    funext r
    simp only [tally,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]
    ring
  refine (near_load (N i) ((N i).spot κ) f hφ hL (k+1) m hθ hθ).trans (le_trans ?_ hee)
  have b₁ : T₀+T₂ ≤ T₀+T₂+T₆ := le_self_add
  have b₂ : T₀+T₆ ≤ T₀+T₂+T₆ := add_le_add_left le_self_add _
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact (mul_le_mul_right ((add_le_add n₀ n₂).trans (b₁.trans hTB)) _).trans_eq hθB
  · exact (mul_le_mul_right ((add_le_add n₀ n₆).trans (b₂.trans hTB)) _).trans_eq hθB
  · refine (mul_le_mul_right hsum _).trans_eq ?_
    rw [← ENNReal.ofReal_mul hA.le]
    congr 1
    field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local
end
