module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Ward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Remote
import Mathlib.Tactic.FinCases

/-! In a separated stress integral the second observation is the
translated physical preparation. Its prediction cost follows from
the fixed mirror estimates for that preparation. The remaining
costs concern only the stresses at bounded radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

open Filter MeasureTheory StatisticalMechanics
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Source (density)
open Wall (vacuum)
open scoped Topology

variable {ι κ : Type*} {l : Filter ι} {m : Filter κ} {N : ι → ℕ}
  {V : ℝ → κ → ι → Wall.Observable} {d C L s : ℝ}
open Stress.Fixed.Gap
variable {k t : ℕ} {X Z : Observable} {y M : ℝ}
open Radial (jet)
variable {A : ι → Observable} {F : ℝ → ℝ} {a : ℝ} {n : ℕ}
  {p : ℝ → κ → ι → Site}

/-- Placement and prediction bounds for the auxiliary terms of one
shell integral. The distant position and radius are specified exactly. -/
def Word.Shell (w : Word k t X Z) (M : ℝ) (x : Site) (q : ℕ) : Prop :=
  w.center (Fin.succ 0) = x ∧ w.radius (Fin.succ 0) = q ∧
    ∀ i : Fin k, prediction (w.read i.succ.succ) (w.radius i.succ.succ) ≤ M

theorem Word.controlled_of_shell {w : Word k t X Z} {x : Site} {q : ℕ}
    {U : Observable} {B : ℝ} (h : w.Shell M x q) (hy : 0 < y)
    (he : ∀ σ, Z σ = U (shift x σ)) (hu : prediction U q ≤ B * y ^ (-d)) :
    w.Controlled (max M B) d y := by
  have hr : w.read (Fin.succ 0) = U := by
    funext σ
    have hv := (w.distant (shift (-x) σ)).trans (he _)
    have hi : shift x (shift (-x) σ) = σ := by funext j; simp [shift, ← add_assoc]
    rwa [h.1, hi] at hv
  refine ⟨?_,fun i => (h.2.2 i).trans (le_max_left _ _)⟩
  rw [hr,h.2.1]
  exact hu.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

def Insertion (l : Filter ι) (m : Filter κ) (N : ι → ℕ)
    (V : ℝ → κ → ι → Wall.Observable) (p : ℝ → κ → ι → Site)
    (A : ι → Observable) (F : ℝ → ℝ) (s d M y : ℝ) (k : ℕ) : Prop :=
  ∀ δ > (0 : ℝ), ∃ᶠ z in m.curry l,
    ∃ (q : ℕ) (b : Fin q → ℝ)
      (w : Fin q → Word k ⌊s * N z.2⌋₊ (A z.2) (s ^ d • ⇑(V (s * y) z.1 z.2))),
      (∑ i, |b i|) ≤ M ∧
      (∀ i, (w i).Shell M (p (s * y) z.1 z.2) (steps (s * y) (N z.2))) ∧
      |(-1) ^ k * jet d (scaled s d F) k y - ∑ i, b i * (w i).value| < δ

theorem Remote.ward (h : Remote l m N V p d C) (ht : Current.BoundedTwist)
    (hd : 0 ≤ d) (hn : Tendsto N l atTop) :
    ∃ B > (0 : ℝ), ∀ {s y : ℝ}, 0 < s → 0 < y →
      ∀ {A : ι → Observable} {F : ℝ → ℝ} {M : ℝ} {k : ℕ},
        Insertion l m N V p A F s d M y k → Ward l m N V A F s d (max M B) y k := by
  obtain ⟨B,hB,hp⟩ := h.local_prediction ht hd hn
  refine ⟨B,hB,?_⟩
  intro s y hs hy A F M k hi δ hδ
  refine ((hi δ hδ).and_eventually (hp s hs y hy)).mono ?_
  rintro z ⟨⟨q,b,w,hb,hw,hu⟩,U,_,_,he,hU⟩
  exact ⟨q,b,w,hb.trans (le_max_left _ _),
    fun i => Word.controlled_of_shell (hw i) hy (U := U) he hU,hu⟩

private theorem make_pair {x : Site} {q : ℕ} {U : Observable} (M : ℝ)
    (ht : 2 ≤ t) (hq : 2 ≤ q) (hx : 10 * ((t : ℝ) + q) < ‖x‖)
    (hf : IsBoundedObservable X) (hf' : DependsOn X (box t : Set Site))
    (hu : IsBoundedObservable U) (hu' : DependsOn U (box q : Set Site))
    (he : ∀ σ, Z σ = U (shift x σ)) : ∃ w : Word 0 t X Z, w.Shell M x q := by
  let c : Fin 2 → Site := ![0,x]
  let r : Fin 2 → ℕ := ![t,q]
  let f : Fin 2 → Observable := ![X,U]
  have hfin (i : Fin 2) : IsBoundedObservable (f i) := by
    fin_cases i
    · exact hf
    · exact hu
  have hloc (i : Fin 2) : DependsOn (f i) (box (r i) : Set Site) := by
    fin_cases i
    · exact hf'
    · exact hu'
  have hstep (i : Fin 2) : 2 ≤ r i := by
    fin_cases i
    · exact ht
    · exact hq
  have hapart : Compact.ApartAt c r := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simpa [c,r] using hx
    · simpa [c,r,add_comm] using hx
    · exact (hij rfl).elim
  exact ⟨⟨c,r,f,rfl,rfl,rfl,fun σ => (he σ).symm,hfin,hloc,hstep,hapart⟩,
    rfl,rfl,fun i => Fin.elim0 i⟩

private theorem radius_gap {r : ℕ} (hr : 0 < r) (hs : 0 < s) (hy : 32 ≤ y) :
    10 * ((⌊s * r⌋₊ : ℝ) + steps (s * y) r) < 3 / 4 * (s * y) * r := by
  have hp : 0 < y := by linarith
  have ha := Nat.floor_le (show 0 ≤ s * r by positivity)
  have hb := Nat.floor_le (show 0 ≤ s * y / 64 * r by positivity)
  have hc := mul_le_mul_of_nonneg_right hy (show 0 ≤ s * r by positivity)
  unfold steps
  linarith only [ha,hb,hc,show 0 < s * r by positivity]

private theorem pair_value {a : ℝ} (V : Wall.Observable) (w : Word 0 t X (a • ⇑V)) :
    w.value = a * ∫ σ, X σ * V σ ∂vacuum := by
  simp [Word.value,mul_left_comm (X _),integral_const_mul]

theorem Remote.zero [l.NeBot] [m.NeBot] (h : Remote l m N V p d C)
    (ht : Current.BoundedTwist) (hd : 0 ≤ d) (hn : Tendsto N l atTop)
    (hs : 0 < s) (hy : 32 ≤ y) (hm : 1 ≤ M) (hx : Probe l N s A)
    (hF : Tendsto (pairing A V (s * y)) (m.curry l) (𝓝 (F (s * y)))) :
    Insertion l m N V p A F s d M y 0 := by
  have hp : 0 < y := by linarith
  obtain ⟨B,_,hb⟩ := h.local_prediction ht hd hn
  have hu : ∀ᶠ z in m.curry l, 0 < N z.2 ∧
      2 ≤ ⌊s * N z.2⌋₊ ∧ 2 ≤ steps (s * y) (N z.2) ∧
      IsBoundedObservable (A z.2) ∧ DependsOn (A z.2) (box ⌊s * N z.2⌋₊ : Set Site) := by
    refine eventually_curry_iff.mpr (.of_forall fun _ => ?_)
    filter_upwards [hn.eventually (eventually_gt_atTop 0),
      ((tendsto_nat_floor_mul_atTop _ hs).comp hn).eventually (eventually_ge_atTop 2),
      ((tendsto_nat_floor_mul_atTop _ (by positivity : 0 < s * y / 64)).comp hn).eventually
        (eventually_ge_atTop 2),hx] with j hj hj' hj'' hj'''
    exact ⟨hj,hj',hj'',hj'''.1,hj'''.2.1⟩
  intro δ hδ
  apply (frequently_curry_iff _).mpr
  apply Eventually.frequently
  suffices ht : ∀ᶠ z in m.curry l, ∃ (q : ℕ) (b : Fin q → ℝ)
      (w : Fin q → Word 0 ⌊s * N z.2⌋₊ (A z.2) (s ^ d • ⇑(V (s * y) z.1 z.2))),
      (∑ i, |b i|) ≤ M ∧
      (∀ i, (w i).Shell M (p (s * y) z.1 z.2) (steps (s * y) (N z.2))) ∧
      |(-1) ^ 0 * jet d (scaled s d F) 0 y - ∑ i, b i * (w i).value| < δ from
    (eventually_curry_iff.mp ht).mono fun _ he => he.frequently
  filter_upwards [hu,h.place_lower hn (mul_pos hs hp),hb s hs y hp,
    Metric.tendsto_nhds.mp (hF.const_mul (s ^ d)) δ hδ] with z hz hpos hz' hf
  obtain ⟨U,hU,hU',he,_⟩ := hz'
  obtain ⟨w,hw⟩ := make_pair (Z := s ^ d • ⇑(V (s * y) z.1 z.2))
    M hz.2.1 hz.2.2.1 ((radius_gap hz.1 hs hy).trans_le hpos) hz.2.2.2.1 hz.2.2.2.2 hU hU' he
  refine ⟨1,fun _ => 1,fun _ => w,by simpa using hm,fun _ => hw,?_⟩
  rw [Real.dist_eq,abs_sub_comm] at hf
  simpa [jet,scaled,pair_value,pairing] using hf


theorem Remote.decay [l.NeBot] [m.NeBot] (h : Remote l m N V p d C)
    (ht : Current.BoundedTwist) (hd : 0 ≤ d) (hn : Tendsto N l atTop)
    (ha : 0 < a) (ha' : 32 ≤ a⁻¹) (hm : 1 ≤ M) (hu : d ≤ n)
    (hi : ∀ s : ℝ, 0 < s → ∀ A : ι → Observable, Probe l N s A →
      ∃ F : ℝ → ℝ,
        (∀ y : ℝ, a⁻¹ * s ≤ y → Tendsto (pairing A V y) (m.curry l) (𝓝 (F y))) ∧
        (∀ y : ℝ, a⁻¹ ≤ y → AnalyticAt ℝ (scaled s d F) y) ∧
        ∀ k : ℕ, 0 < k → k ≤ n + 1 → ∀ y : ℝ, a⁻¹ ≤ y →
          Insertion l m N V p A F s d M y k) :
    ∃ D > (0 : ℝ), Decay l m N V d D a⁻¹ := by
  obtain ⟨B,hB,hp⟩ := h.ward ht hd hn
  have ha₁ : a ≤ 1 := (inv_le_inv₀ one_pos ha).mp
    (by rw [inv_one]; linarith only [ha'])
  refine decay_of_ward ht ha ha₁ (lt_max_of_lt_right hB : 0 < max M B) hu ?_
  intro s hs A hA
  obtain ⟨F,hF,hf,hI⟩ := hi s hs A hA
  refine ⟨F,fun y hy => hF y hy.le,hf,?_⟩
  intro k hk y hy
  apply hp hs ((inv_pos.mpr ha).trans_le hy)
  cases k with
  | zero =>
    apply h.zero ht hd hn hs (ha'.trans hy) hm hA
    apply hF
    rw [mul_comm a⁻¹]
    exact mul_le_mul_of_nonneg_left hy hs.le
  | succ k => exact hI _ (Nat.succ_pos k) hk y hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior
end
