module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Enter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Spread
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Layer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Canon
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A removed template starts one level later. Its exact coefficients
are retained along with the decay estimates for its letter layers. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Finset MeasureTheory Reference
open Critical Stress.Fixed Meet
open NonGaussian (betaChi)
open Meet.Reading (Hilbert)
open Feedback
open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open Thermal.Exclusion.Wall.Prediction (Pin)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
local notation "θ" => StatisticalMechanics.shift (N := 2)


theorem canon_zero_decays {B : Type} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {p : Letters B} (hp : ∀ S x, 0 < entries p S x) (k : ℕ) (d : ℝ) :
    Decays p k d 0 (canon hp 0) := by
  have hv (r : ℕ) : Carrier.inner hp 0 r = 0 := by
    cases r with
    | zero => rfl
    | succ r => exact map_zero _
  have hz (r : ℕ) : layer_size p k (canon hp 0) r = 0 := by
    rw [layer_size,expand_canon,map_zero,hv,sub_zero,← toReal_eLpNorm,
      eLpNorm_congr_ae (Lp.coeFn_zero _ _ _),eLpNorm_zero,ENNReal.toReal_zero]
  constructor <;> simp [hz]

theorem Stage.kernel_uniform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : ProbabilityMeasure Ω}
    (hν : IsFreeBoundaryState betaChi ν) {H : ℝ} (hH : 0 < H) (hp : Pin H) :
    ∃ δ₀ > (0:ℝ), ∀ m : ℕ, ∀ {C : ℝ}, 0 < C →
    ∀ k : ℕ, 0 < k → ∀ κ > (0:ℝ), ∃ d > (0:ℝ), ∃ D > (0:ℝ),
    ∃ ρ ∈ Set.Ioo (0:ℝ) 1, ∀ {B : Type} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
      [Nonempty B] {s n : ℕ} {K : Channel (width m) B} {c : Law B} {β : Group3 →* Equiv.Perm B}
      {ℓ : ℕ → ℕ} {P : ∀ i, Recovery.Letter.Sensor B 0 (ℓ i)} {q : ℕ → Letters B} {δ η : ℝ}
      {low : ℕ → E → Ω → ℝ} {coef : ℕ → (Ω → ℝ) → E} {𝒱 : ℕ → Set (Ω → B → ℝ)}
      (h : Stage ν m s n K c β ℓ P q κ δ C η low coef 𝒱), δ ≤ δ₀ → 2*((width m:ℝ)^3*H*η) ≤ 1 →
      ∀ {Λ : ∀ i, E →ₗ[ℝ] Hilbert (q i)}, (∀ i < n, ∀ x, Reads (reader (P (i+1))) ν (Λ (i+1) x)
        (spread (grid (width (ℓ i)) m) (low i x)) fun _ _ => 0) →
      (∀ i < n, ∀ x, low i x ∈ Even ν) → (∀ g b, c.mass (β g b) = c.mass b) →
      ∀ {i : ℕ}, i < n → ∀ x : E, ∃ b : ℕ → E, b (i+1) = 0 ∧
        (x ≠ 0 → ∀ l, b (i+1+l+1) = kernelAt m (fun j => width (ℓ j)) low coef i x l) ∧
        ∀ l, i+1+l ≤ n →
        Decays (q (i+1+l+1)) (2*k) d (D*‖x‖*ρ^l)
          (canon (h.reported (i+1+l+1)).entries_pos (h.run Λ (i+1) (Λ (i+1) x) b (i+1+l+1))) ∧
        (i+1+l < n → ‖b (i+1+l+1)‖ ≤ D*‖x‖*(1/2)^l) := by
  obtain ⟨δ₀,hδ₀,henter⟩ := Stage.enter_uniform (E := E) hν hH hp
  refine ⟨δ₀,hδ₀,fun m {C} hC k hk κ hκ => ?_⟩
  obtain ⟨d,hd,D,hD,ρ,hρ,henter⟩ := henter m hC k hk κ hκ
  let N : ℝ := (box m).card
  have hN : 1 ≤ N := by
    have : 0 < (box m).card := card_pos.mpr ⟨0,Construction.WallGate.origin_mem _⟩
    exact Nat.one_le_cast.mpr this
  let R := 4*N^2*C
  have hR : 0 < R := by positivity
  refine ⟨d,hd,(D+C)*R,by positivity,ρ,hρ,?_⟩
  intro B _ _ _ _ s n K c β ℓ P q δ η low coef 𝒱 h hδ hη Λ hΛ hlow hflat i hi x
  by_cases hx : x = 0
  · subst hx
    refine ⟨fun _ => 0,rfl,fun hne => (hne rfl).elim,fun l _ => ⟨?_,fun _ => ?_⟩⟩
    · have h₁ := h.run_sum (Λ := Λ) (a := i+1) (∅ : Finset ℕ) (fun _ => 0) (fun _ _ => 0)
        (j := i+1+l+1) (by omega)
      simp only [sum_empty] at h₁
      rw [map_zero,h₁,norm_zero,mul_zero,zero_mul]
      exact canon_zero_decays _ _ _
    · simp only [norm_zero,mul_zero,zero_mul,le_refl]
  have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hr := h.course.removal i hi
  have hsteps := h.course.steps
  let F := low i x
  let Y := gather (width (ℓ i)) m F
  have hF : F ∈ Even ν := hlow i hi x
  have hY : Y ∈ Even ν := Even.gather hν hF _ _
  let X := fromWall (width (ℓ (i+1))) Y
  have hX : X ∈ Even ν := Even.wall hν hY _
  have hYs : DependsOn Y (box (width (ℓ (i+1))) : Set Site) :=
    gather_support (hr.support x) (hsteps.inside i)
  have hXs : DependsOn X (box (width (ℓ (i+1))) : Set Site) :=
    wall_support hY.2.measurable hYs (hsteps.positive (i+1)) le_rfl
  let V := spreadChange (reader (P (i+1+1))) c (ℓ (i+1+1)) (width (ℓ (i+1)))
    (grid (width (ℓ (i+1))) m) Y
  have hwidth : width (ℓ (i+1)) ≤ ℓ (i+1+1) := h.course.cells.wall (i+1)
  have hV : V ∈ 𝒱 (i+1) := h.member (i+1) V (spread_continuous hν (h.continuous _) hY _)
    (spread_support (hsteps.positive (i+1)) hwidth hY.2.measurable hYs _) (spreadChange_zero _ _ _ _ _ _)
    (spread_covariant hν (h.covariant _) hflat hY)
  have hYb (σ : Ω) : |Y σ| ≤ N*(C*‖x‖) :=
    (gather_abs _ _ _ _).trans ((sum_le_card_nsmul _ _ _ fun e _ => hr.size x _).trans_eq
      (nsmul_eq_mul _ _))
  have hL : 0 < R*‖x‖ := mul_pos hR hx'
  have hNN : N ≤ N^2 := by nlinarith only [hN]
  have hbase : 0 ≤ C*‖x‖ := by positivity
  have hXb (σ : Ω) : |X σ| ≤ R*‖x‖ := by
    refine (wall_bound hYb _ σ).trans ?_
    have h₁ := mul_le_mul_of_nonneg_right hNN hbase
    have h₂ : R*‖x‖ = 4*(N^2*(C*‖x‖)) := by unfold R; ring
    rw [h₂]
    have h₃ : 0 ≤ N^2*(C*‖x‖) := by positivity
    linarith only [h₁,h₃]
  have hVb (σ : Ω) : total V σ ≤ R*‖x‖ := by
    refine (total_change c (hsteps.positive (i+1)) Y σ).trans ?_
    have h₁ : gather (width (ℓ (i+1))) m (fun τ => |Y τ-fromWall (width (ℓ (i+1))) Y τ|) σ ≤
        N*(2*(N*(C*‖x‖))) := by
      refine (sum_le_card_nsmul _ _ _ fun e _ => ?_).trans_eq (nsmul_eq_mul _ _)
      exact (abs_sub _ _).trans ((add_le_add (hYb _) (wall_bound hYb _ _)).trans_eq (two_mul _).symm)
    refine (mul_le_mul_of_nonneg_left h₁ zero_le_two).trans_eq ?_
    unfold R
    ring
  have hT (e : Site) : MeasurePreserving (θ e) ν.toMeasure ν.toMeasure :=
    (NonGaussian.Threshold.state_of_free hν).stationary e
  have hz : ∀ b : B, IsBoundedObservable fun _ : Ω => (0:ℝ) := fun _ => .of_continuous continuous_const
  have hnext := h.grow (i+1)
  have hcell := (hΛ i hi x).cell (U' := reader (P (i+1+1))) (s' := width (ℓ (i+1))*s)
    (r' := width (ℓ (i+1))) (ℓ := ℓ (i+1)) (hsteps.positive i) (Even.bounded hF) hz
    (fun _ => sum_const_zero) (StatisticalMechanics.free_isGibbs hν) h.interior (h.homogeneous (i+1))
    (h.reported (i+1)).entries_pos (h.push (i+1) (by omega)) (h.course.coarse i hi) hT
    (h.course.repeated i hi.le) (hnext ▸ h.course.inner (i+1) hi) (h.course.slack (i+1)).1
    (hsteps.positive (i+1)) (hnext ▸ (h.course.slack (i+1)).2) c (fun b => by
      simp only [outward_zero]
      exact hz b)
  rw [← hnext] at hcell
  have hchange : nextChange (reader (P (i+1))) (reader (P (i+1+1))) K c (ℓ (i+1)) (ℓ (i+1+1))
      (width (ℓ (i+1))) (width (ℓ i)) F (fun _ _ => 0) = V := by
    funext σ b
    unfold nextChange
    simp only [outward_zero]
    rw [show gibbsAverage (box (ℓ (i+1+1)-1)) (fun _ : Ω => (0:ℝ)) σ = 0 from integral_zero _ _,zero_add]
  obtain ⟨b,hb,hrecord,hdecay⟩ := henter h hδ hη hΛ (a₀ := i+1) (a := i+1) (Nat.le_succ _) hi
    (G := Λ (i+1) x) hX hXs hV hL hXb hVb fun b hb => by
      rw [h.run_step le_rfl,h.run_start,hb (i+1) (Nat.lt_succ_self _),map_zero,sub_zero,
        h.next_eq (show i+1 < n+1 by omega),← hchange]
      exact hcell
  refine ⟨b,hb (i+1) (Nat.lt_succ_self _),fun _ => hrecord,fun l hl => ?_⟩
  obtain ⟨hw,hb'⟩ := hdecay l hl
  have hρl := pow_nonneg hρ.1.le l
  refine ⟨hw.mono le_rfl le_rfl ?_,fun hl' => (hb' hl').trans ?_⟩
  · have h₁ : 0 ≤ C*R*‖x‖*ρ^l := by positivity
    linarith only [h₁]
  · have h₁ : 0 ≤ D*R*‖x‖*(1/2:ℝ)^l := by positivity
    linarith only [h₁]

theorem Stage.kernel_recorded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : ProbabilityMeasure Ω}
    (hν : IsFreeBoundaryState betaChi ν) {H : ℝ} (hH : 0 < H) (hp : Pin H) (m : ℕ) {C : ℝ}
    (hC : 0 < C) : ∃ δ₀ > (0:ℝ), ∀ k : ℕ, 0 < k → ∀ κ > (0:ℝ), ∃ d > (0:ℝ), ∃ D > (0:ℝ),
    ∃ ρ ∈ Set.Ioo (0:ℝ) 1, ∀ {B : Type} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
      [Nonempty B] {s n : ℕ} {K : Channel (width m) B} {c : Law B} {β : Group3 →* Equiv.Perm B}
      {ℓ : ℕ → ℕ} {P : ∀ i, Recovery.Letter.Sensor B 0 (ℓ i)} {q : ℕ → Letters B} {δ η : ℝ}
      {low : ℕ → E → Ω → ℝ} {coef : ℕ → (Ω → ℝ) → E} {𝒱 : ℕ → Set (Ω → B → ℝ)}
      (h : Stage ν m s n K c β ℓ P q κ δ C η low coef 𝒱), δ ≤ δ₀ → 2*((width m:ℝ)^3*H*η) ≤ 1 →
      ∀ {Λ : ∀ i, E →ₗ[ℝ] Hilbert (q i)}, (∀ i < n, ∀ x, Reads (reader (P (i+1))) ν (Λ (i+1) x)
        (spread (grid (width (ℓ i)) m) (low i x)) fun _ _ => 0) →
      (∀ i < n, ∀ x, low i x ∈ Even ν) → (∀ g b, c.mass (β g b) = c.mass b) →
      ∀ {i : ℕ}, i < n → ∀ x : E, ∃ b : ℕ → E, b (i+1) = 0 ∧
        (x ≠ 0 → ∀ l, b (i+1+l+1) = kernelAt m (fun j => width (ℓ j)) low coef i x l) ∧
        ∀ l, i+1+l ≤ n →
        (∃ w, Decays (q (i+1+l+1)) (2*k) d (D*‖x‖*ρ^l) w ∧
          summed (q (i+1+l+1)) w = h.run Λ (i+1) (Λ (i+1) x) b (i+1+l+1)) ∧
        (i+1+l < n → ‖b (i+1+l+1)‖ ≤ D*‖x‖*(1/2)^l) := by
  obtain ⟨δ₀,hδ₀,hkernel⟩ := Stage.kernel_uniform (E := E) hν hH hp
  refine ⟨δ₀,hδ₀,fun k hk κ hκ => ?_⟩
  obtain ⟨d,hd,D,hD,ρ,hρ,hkernel⟩ := hkernel m hC k hk κ hκ
  refine ⟨d,hd,D,hD,ρ,hρ,?_⟩
  intro B _ _ _ _ s n K c β ℓ P q δ η low coef 𝒱 h hδ hη Λ hΛ hlow hflat i hi x
  obtain ⟨b,hb,hr,hdecay⟩ := hkernel h hδ hη hΛ hlow hflat hi x
  refine ⟨b,hb,hr,fun l hl => ?_⟩
  obtain ⟨h₁,h₂⟩ := hdecay l hl
  exact ⟨⟨_,h₁,(canon_hasSum (h.reported (i+1+l+1)).entries_pos _ hd (by omega) h₁).tsum_eq⟩,h₂⟩

theorem Stage.kernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : ProbabilityMeasure Ω}
    (hν : IsFreeBoundaryState betaChi ν) {H : ℝ} (hH : 0 < H) (hp : Pin H) (m : ℕ) {C : ℝ}
    (hC : 0 < C) : ∃ δ₀ > (0:ℝ), ∀ k : ℕ, 0 < k → ∀ κ > (0:ℝ), ∃ d > (0:ℝ), ∃ D > (0:ℝ),
    ∃ ρ ∈ Set.Ioo (0:ℝ) 1, ∀ {B : Type} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
      [Nonempty B] {s n : ℕ} {K : Channel (width m) B} {c : Law B} {β : Group3 →* Equiv.Perm B}
      {ℓ : ℕ → ℕ} {P : ∀ i, Recovery.Letter.Sensor B 0 (ℓ i)} {q : ℕ → Letters B} {δ η : ℝ}
      {low : ℕ → E → Ω → ℝ} {coef : ℕ → (Ω → ℝ) → E} {𝒱 : ℕ → Set (Ω → B → ℝ)}
      (h : Stage ν m s n K c β ℓ P q κ δ C η low coef 𝒱), δ ≤ δ₀ → 2*((width m:ℝ)^3*H*η) ≤ 1 →
      ∀ {Λ : ∀ i, E →ₗ[ℝ] Hilbert (q i)}, (∀ i < n, ∀ x, Reads (reader (P (i+1))) ν (Λ (i+1) x)
        (spread (grid (width (ℓ i)) m) (low i x)) fun _ _ => 0) →
      (∀ i < n, ∀ x, low i x ∈ Even ν) → (∀ g b, c.mass (β g b) = c.mass b) →
      ∀ {i : ℕ}, i < n → ∀ x : E, ∃ b : ℕ → E, b (i+1) = 0 ∧ ∀ l, i+1+l ≤ n →
        (∃ w, Decays (q (i+1+l+1)) (2*k) d (D*‖x‖*ρ^l) w ∧
          summed (q (i+1+l+1)) w = h.run Λ (i+1) (Λ (i+1) x) b (i+1+l+1)) ∧
        (i+1+l < n → ‖b (i+1+l+1)‖ ≤ D*‖x‖*(1/2)^l) := by
  obtain ⟨δ₀,hδ₀,hkernel⟩ := Stage.kernel_recorded (E := E) hν hH hp m hC
  refine ⟨δ₀,hδ₀,fun k hk κ hκ => ?_⟩
  obtain ⟨d,hd,D,hD,ρ,hρ,hkernel⟩ := hkernel k hk κ hκ
  refine ⟨d,hd,D,hD,ρ,hρ,?_⟩
  intro B _ _ _ _ s n K c β ℓ P q δ η low coef 𝒱 h hδ hη Λ hΛ hlow hflat i hi x
  obtain ⟨b,hb,_,hdecay⟩ := hkernel h hδ hη hΛ hlow hflat hi x
  exact ⟨b,hb,hdecay⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
