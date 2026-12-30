module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Template.Slide
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The slope of the tables of energy three is of order `L⁻⁴` at a wall of
distance `L`, and the divergence of a conserved tensor of tables tends to
zero with the scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric
open Critical.Interaction (Scales)
open Stress (magneticExtension)
open Stress.Insertion.Radial (UnitRadius Eigen Primary angles)
open Stress.Visible.Spin (Family Covariant)
open Equator.Rigid (Measured Growth normalizedKernel normalized_twoPoint)
open Mobius Mobius.Table
open Selection.Letter.Packet.Field.Radial
open Uniqueness.Rank.Radial.Wall.Read (space)
open Thermal.Infrared.Energy (cut)
open scoped Topology

variable {Q : FieldLaw 2} {Δ : ℝ}

theorem slide_scaled (e : ℝ) (i : Fin 3) (t : ℝ) (W : Table) :
    slide i (t*e) (scaled Δ e W) = (e^(3:ℝ))⁻¹ • stretch Δ e (slide i t W) := by
  rw [scaled,map_smul,slide,slide,stretch,push_push,push_push]
  have h : ((fun x : Point 2 => x + (t*e) • axis i) ∘ fun x => e • x) = (fun x => e • x) ∘ fun x => x + t • axis i := by
    funext x
    change e • x + (t*e) • axis i = e • (x + t • axis i)
    rw [smul_add,smul_smul,mul_comm t e]
  rw [h]
  simp only [mul_one,one_mul]

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest}

/-- A common price of the shifts of one table. -/
theorem slide_common_of_fixed (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField F) (hp : p ≠ 0)
    (hf : ∀ t, Equator.Orbit.timeAct p t Q = Q) (hQ : Q ∈ clusterLaws ν F p) (hs : Scales Q Δ) {W : Table}
    (hW : W ∈ Clean (Inner 0 (unit/64))) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (i : Fin 3) (t : ℝ), 0 ≤ t → t ≤ unit/4 →
      Moved hν F p Q Δ (slide i t W) 0 unit M ∧ Priced hν F p Q (slide i t W) 1 M := by
  obtain ⟨_,hgrow⟩ := Growth.of_twist hν Current.bounded_twist
  have hU := normalized_twoPoint hν hS hp hQ (hgrow.unit hν hS hp hQ) hs
  have hu := unit_pos
  have hball : W ∈ Clean (Ball 0 (unit/64)) := clean_mono (inner_ball 0 _) hW
  have hball' : W ∈ Clean (ball 0 (unit/64)) := clean_mono (inner_unit_ball le_rfl) hW
  obtain ⟨m₁,hm₁⟩ := moved_exists_of_fixed (hν := hν) hS hp hf hQ hU hball
  obtain ⟨m₂,hm₂⟩ := priced hν hS hp hQ (by positivity) hball'
  obtain ⟨C₁,hC₁,h₁⟩ := slide_moved hν
  obtain ⟨C₂,hC₂,h₂⟩ := product hν
  refine ⟨C₁*|m₁| + C₂*|m₂|,by positivity,fun i t ht ht' => ⟨?_,?_⟩⟩
  · exact (h₁ hQ hball (hm₁.mono (le_abs_self _)) i t ht ht').mono (le_add_of_nonneg_right (by positivity))
  have h := h₂ hQ (n := 1) (fun _ => t • axis i) (fun _ => unit/64) (fun _ => |m₂|) (fun _ => W) (R := 1)
    one_pos (fun _ => by positivity) (fun _ => hball') (fun a b hab => absurd (Subsingleton.elim a b) hab)
    (fun _ => by
      have h₃ : ‖(t • axis i : Point 2)‖ ≤ t := by
        have h₄ : ‖(axis i : Point 2)‖ = 1 := by rw [axis,Pi.norm_single,norm_one]
        rw [norm_smul,h₄,mul_one,Real.norm_of_nonneg ht]
      unfold unit at ht' ⊢
      linarith only [h₃,ht']) (fun _ => hm₂.mono (le_abs_self _))
  have h₄ : Priced hν F p Q (slide i t W) 1 (C₂*|m₂|) := by simpa [slide_place] using h
  exact h₄.mono (le_add_of_nonneg_left (by positivity))

theorem priced_sub {hν : IsFreeBoundaryState betaChi ν} {S T : Table} {r M N : ℝ} (h₁ : Priced hν F p Q S r M) (h₂ : Priced hν F p Q T r N) :
    Priced hν F p Q (S - T) r (M + N) := by
  have h := h₁.add (h₂.smul (-1))
  rwa [neg_one_smul,← sub_eq_add_neg,abs_neg,abs_one,one_mul] at h

theorem moved_sub {hν : IsFreeBoundaryState betaChi ν} {S T : Table} {c : Point 2} {r M N : ℝ} (h₁ : Moved hν F p Q Δ S c r M)
    (h₂ : Moved hν F p Q Δ T c r N) : Moved hν F p Q Δ (S - T) c r (M + N) := by
  have h := h₁.add (h₂.smul (-1))
  rwa [neg_one_smul,← sub_eq_add_neg,abs_neg,abs_one,one_mul] at h

/-- Return of a price in the unit frame to the scale `e`. -/
theorem unscale_of_fixed (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField F) (hp : p ≠ 0)
    (hf : ∀ t, Equator.Orbit.timeAct p t Q = Q) (hQ : Q ∈ clusterLaws ν F p) (hs : Scales Q Δ) {Z : Table}
    (hZ : Z ∈ Clean (Inner 0 unit)) {A b : ℝ} (h : ∀ L, 2 < L → Priced hν F p Q Z L (A/L^b))
    {e L : ℝ} (he : 0 < e) (hL : 2*e < L) :
    Priced hν F p Q ((e^(3:ℝ))⁻¹ • stretch Δ e Z) L (A*e^(b-3)/L^b) := by
  obtain ⟨_,hgrow⟩ := Growth.of_twist hν Current.bounded_twist
  have hU := normalized_twoPoint hν hS hp hQ (hgrow.unit hν hS hp hQ) hs
  have hLe : 2 < L/e := (lt_div_iff₀ he).mpr hL
  have hL₀ : 0 < L := by linarith only [he,hL]
  have hin : Z ∈ Clean (ball 0 (L/e)) := clean_mono (inner_unit_ball (by unfold unit; linarith only [hLe])) hZ
  have hep : 0 < e^(3:ℝ) := Real.rpow_pos_of_pos he _
  have h₄ := (Priced.stretch_of_fixed hν hS hp hf hQ hU (by linarith only [hLe]) he hin (h _ hLe)).smul (e^(3:ℝ))⁻¹
  rw [mul_div_cancel₀ L he.ne',abs_of_pos (inv_pos.mpr hep),Real.div_rpow hL₀.le he.le] at h₄
  refine h₄.mono (le_of_eq ?_)
  rw [Real.rpow_sub he]
  field_simp

/-- The price of a small shift. -/
theorem slope_price_of_fixed (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField F) (hp : p ≠ 0)
    (hf : ∀ t, Equator.Orbit.timeAct p t Q = Q) (hQ : Q ∈ clusterLaws ν F p) (hs : Scales Q Δ) (s : System Q Δ)
    {v : space Q Δ} (hv : Eigen (magneticExtension (normalizedKernel Q)) Δ 3 v) {W : Table}
    (hW : W ∈ Clean (Inner 0 (unit/64))) {V : Set (Point 2)} (hWV : W ∈ Clean V) {κ : ℝ} (hκ : κ ≤ unit/4)
    (hV : ∀ i, Free κ (unit/64) i V) (hx : cut s.geometry.conformal s.geometry.bounded 3
      (Table.state (normalizedKernel Q) Δ W) = v) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (i : Fin 3) (e : ℝ), 0 < e → ∀ t ∈ Set.Icc 0 κ, ∀ L, 2*e < L →
      Priced hν F p Q (slide i (t*e) (scaled Δ e W) - scaled Δ e W) L (M*e/L^(4:ℝ)) := by
  obtain ⟨m,hm,hcommon⟩ := slide_common_of_fixed hν hS hp hf hQ hs hW
  obtain ⟨C₁,hC₁,h₁⟩ := rest_power hν (b := 4) (by norm_num)
  obtain ⟨C₂,hC₂,h₂⟩ := state_price hν
  have hu := unit_pos
  have hsmall : unit/64 ≤ unit := by linarith only [hu]
  have hone : unit/64 ≤ 1 := by unfold unit; norm_num
  refine ⟨C₁*(2*m + C₂*(2*m)),by positivity,fun i e he t ht L hL => ?_⟩
  have h₀ := hcommon i 0 le_rfl (by positivity)
  rw [slide_zero hW] at h₀
  have ht' := hcommon i t ht.1 (ht.2.trans hκ)
  have hZ : slide i t W - W ∈ Clean (Inner 0 unit) := Submodule.sub_mem _
    (clean_slide hWV (hV i) hsmall ht) (clean_mono (inner_mono hsmall) hW)
  have hmove := moved_sub ht'.1 h₀.1
  have hprice := priced_sub ht'.2 h₀.2
  rw [← two_mul] at hmove hprice
  have hfall := falls_slide s hv hWV (fun x hx r hr => inner_mono hone (hV i x hx r hr)) hx ht
  have hnorm := h₂ hS hp hQ s (by positivity) hZ hmove
  have hfall' : Falls Q Δ 4 0 (C₂*(2*m)) (slide i t W - W) := fun r h₃ hr =>
    (hfall r h₃ hr).trans (mul_le_mul_of_nonneg_left hnorm (Real.rpow_nonneg hr.1.le _))
  have h := unscale_of_fixed hν hS hp hf hQ hs hZ (h₁ hS hp hQ s (by positivity) (by positivity) le_rfl hZ hmove hprice
    hfall' · · (by rw [mul_zero]; exact zero_le_one)) he hL
  rw [map_sub,smul_sub,← slide_scaled e,show (4:ℝ)-3 = 1 by norm_num,Real.rpow_one] at h
  exact h

/-- The price of the divergence. -/
theorem divergence_price_of_fixed (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField F) (hp : p ≠ 0)
    (hf : ∀ t, Equator.Orbit.timeAct p t Q = Q) (hQ : Q ∈ clusterLaws ν F p) (hs : Scales Q Δ) (s : System Q Δ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {T : Family (Primary (magneticExtension (normalizedKernel Q)) Δ 3)},
      Covariant (angles s.geometry.conformal s.geometry.bounded 3) T → ∀ (j : Fin 3) {W : Fin 3 → Table}
      {V : Set (Point 2)} {κ : ℝ}, (∀ i, W i ∈ Clean (Inner 0 (unit/64))) → (∀ i, W i ∈ Clean V) → 0 < κ →
      κ ≤ unit/4 → (∀ i, Free κ (unit/64) i V) →
      (∀ i, cut s.geometry.conformal s.geometry.bounded 3 (Table.state (normalizedKernel Q) Δ (W i)) = (T i j).val) →
        ∃ M : ℝ, 0 ≤ M ∧ ∀ e : ℝ, 0 < e → ∀ L, 2*e < L →
          Priced hν F p Q ((κ*e)⁻¹ • ∑ i, (slide i (κ*e) (scaled Δ e (W i)) - scaled Δ e (W i))) L
            (M*e^δ/L^(4+δ)) := by
  obtain ⟨δ,hδ,hdiv⟩ := falls_divergence s
  refine ⟨δ,hδ,?_⟩
  intro T hT j W V κ hW hWV hκ₀ hκ hV hx
  choose m hm hcommon using fun i => slide_common_of_fixed hν hS hp hf hQ hs (hW i)
  obtain ⟨C₁,hC₁,h₁⟩ := rest_power hν (b := 4+δ) (by linarith)
  have hu := unit_pos
  have hsmall : unit/64 ≤ unit := by linarith only [hu]
  have hone : unit/64 ≤ 1 := by unfold unit; norm_num
  let Z := ∑ i, (slide i κ (W i) - W i)
  have ht : κ ∈ Set.Icc 0 κ := ⟨hκ₀.le,le_rfl⟩
  have h₀ (i : Fin 3) : Moved hν F p Q Δ (W i) 0 unit (m i) ∧ Priced hν F p Q (W i) 1 (m i) := by
    have := hcommon i i 0 le_rfl (by positivity)
    rwa [slide_zero (hW i)] at this
  have hmove (i : Fin 3) := moved_sub (hcommon i i κ hκ₀.le hκ).1 (h₀ i).1
  have hprice (i : Fin 3) := priced_sub (hcommon i i κ hκ₀.le hκ).2 (h₀ i).2
  let m' := (m 0 + m 0) + (m 1 + m 1) + (m 2 + m 2)
  have hm' : 0 ≤ m' := by
    unfold m'
    linarith only [hm 0,hm 1,hm 2]
  have hZm : Moved hν F p Q Δ Z 0 unit m' := by
    unfold Z
    rw [Fin.sum_univ_three]
    exact ((hmove 0).add (hmove 1)).add (hmove 2)
  have hZp : Priced hν F p Q Z 1 m' := by
    unfold Z
    rw [Fin.sum_univ_three]
    exact ((hprice 0).add (hprice 1)).add (hprice 2)
  have hZ : Z ∈ Clean (Inner 0 unit) := Submodule.sum_mem _ fun i _ => Submodule.sub_mem _
    (clean_slide (hWV i) (hV i) hsmall ht) (clean_mono (inner_mono hsmall) (hW i))
  have hfall := hdiv hT j hWV (fun i x hx r hr => inner_mono hone (hV i x hx r hr)) hx κ ht
  let z := ‖Table.state (normalizedKernel Q) Δ Z‖
  refine ⟨κ⁻¹*(C₁*(m'+z)),by positivity,fun e he L hL => ?_⟩
  have h := (unscale_of_fixed hν hS hp hf hQ hs hZ (h₁ hS hp hQ s hm' (norm_nonneg _) le_rfl hZ hZm hZp
    hfall · · (by rw [mul_zero]; exact zero_le_one)) he hL).smul (κ*e)⁻¹
  have hback : (e^(3:ℝ))⁻¹ • stretch Δ e Z = ∑ i, (slide i (κ*e) (scaled Δ e (W i)) - scaled Δ e (W i)) := by
    unfold Z
    rw [map_sum,Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_sub,smul_sub,← slide_scaled e]
      rfl
  rw [hback,abs_of_pos (inv_pos.mpr (mul_pos hκ₀ he))] at h
  refine h.mono (le_of_eq ?_)
  rw [show 4+δ-3 = δ+1 by ring,Real.rpow_add_one he.ne']
  field_simp
  rfl

theorem slide_common (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField F) (hp : p ≠ 0)
    (hw : Measured ν F p) (hQ : Q ∈ clusterLaws ν F p) (hs : Scales Q Δ) {W : Table}
    (hW : W ∈ Clean (Inner 0 (unit/64))) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (i : Fin 3) (t : ℝ), 0 ≤ t → t ≤ unit/4 →
      Moved hν F p Q Δ (slide i t W) 0 unit M ∧ Priced hν F p Q (slide i t W) 1 M :=
  slide_common_of_fixed hν hS hp (hw.fixed hν hS hp hQ) hQ hs hW

theorem unscale (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField F) (hp : p ≠ 0)
    (hw : Measured ν F p) (hQ : Q ∈ clusterLaws ν F p) (hs : Scales Q Δ) {Z : Table}
    (hZ : Z ∈ Clean (Inner 0 unit)) {A b : ℝ} (h : ∀ L, 2 < L → Priced hν F p Q Z L (A/L^b))
    {e L : ℝ} (he : 0 < e) (hL : 2*e < L) :
    Priced hν F p Q ((e^(3:ℝ))⁻¹ • stretch Δ e Z) L (A*e^(b-3)/L^b) :=
  unscale_of_fixed hν hS hp (hw.fixed hν hS hp hQ) hQ hs hZ h he hL

theorem slope_price (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField F) (hp : p ≠ 0)
    (hw : Measured ν F p) (hQ : Q ∈ clusterLaws ν F p) (hs : Scales Q Δ) (s : System Q Δ)
    {v : space Q Δ} (hv : Eigen (magneticExtension (normalizedKernel Q)) Δ 3 v) {W : Table}
    (hW : W ∈ Clean (Inner 0 (unit/64))) {V : Set (Point 2)} (hWV : W ∈ Clean V) {κ : ℝ} (hκ : κ ≤ unit/4)
    (hV : ∀ i, Free κ (unit/64) i V) (hx : cut s.geometry.conformal s.geometry.bounded 3
      (Table.state (normalizedKernel Q) Δ W) = v) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (i : Fin 3) (e : ℝ), 0 < e → ∀ t ∈ Set.Icc 0 κ, ∀ L, 2*e < L →
      Priced hν F p Q (slide i (t*e) (scaled Δ e W) - scaled Δ e W) L (M*e/L^(4:ℝ)) :=
  slope_price_of_fixed hν hS hp (hw.fixed hν hS hp hQ) hQ hs s hv hW hWV hκ hV hx

theorem divergence_price (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField F) (hp : p ≠ 0)
    (hw : Measured ν F p) (hQ : Q ∈ clusterLaws ν F p) (hs : Scales Q Δ) (s : System Q Δ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {T : Family (Primary (magneticExtension (normalizedKernel Q)) Δ 3)},
      Covariant (angles s.geometry.conformal s.geometry.bounded 3) T → ∀ (j : Fin 3) {W : Fin 3 → Table}
      {V : Set (Point 2)} {κ : ℝ}, (∀ i, W i ∈ Clean (Inner 0 (unit/64))) → (∀ i, W i ∈ Clean V) → 0 < κ →
      κ ≤ unit/4 → (∀ i, Free κ (unit/64) i V) →
      (∀ i, cut s.geometry.conformal s.geometry.bounded 3 (Table.state (normalizedKernel Q) Δ (W i)) = (T i j).val) →
        ∃ M : ℝ, 0 ≤ M ∧ ∀ e : ℝ, 0 < e → ∀ L, 2*e < L →
          Priced hν F p Q ((κ*e)⁻¹ • ∑ i, (slide i (κ*e) (scaled Δ e (W i)) - scaled Δ e (W i))) L
            (M*e^δ/L^(4+δ)) :=
  divergence_price_of_fixed hν hS hp (hw.fixed hν hS hp hQ) hQ hs s

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
