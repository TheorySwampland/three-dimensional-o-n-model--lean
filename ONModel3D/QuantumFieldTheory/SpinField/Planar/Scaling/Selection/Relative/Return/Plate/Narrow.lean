module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Plate.Absorb
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Plate.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Plate.Relative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Count.Center
import Mathlib.Tactic.Positivity

/-! The narrow event forces simultaneous coverage of all positive
holding times. The complementary event is charged once, under the
same ordinary bridge law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Sheet

open MeasureTheory NonGaussian.Bridge
open Current.Twist.Row.Label (clock continuous_clock)
open Current.Twist.Row.Aperture.Time (graph clear_small)
open Thermal.Length Thermal.Length.Arrival
open scoped ENNReal

variable {N L r t : ℕ} {w : Site} {q p : ↥(box N) → ℝ} {D ε : ℝ}

def large (q : ↥(box N) → ℝ) (w : Site) (r : ℕ) :=
  clock q (plate r 0) (place N w)

def small (q : ↥(box N) → ℝ) (w : Site) (r t : ℕ) (p : ↥(box N) → ℝ) :=
  ∑ c ∈ plate (2*r) 0, clock q (plate t c) (place N w) p ^ 2

theorem continuous_large : Continuous (large q w r) := continuous_clock ..

theorem continuous_small : Continuous (small q w r t) :=
  continuous_finsetSum _ fun _ _ => (continuous_clock ..).pow _

theorem cover (hl : 3 ≤ L) (hq : Linear.Clear q w (L*r))
    (ht : t ≤ r) (hp : p ≤ q) (h : seen q p ∈ tight (w 0) t) :
    (t:ℝ)^2 * large q w r p ^ 2 ≤ small q w r t p := by
  let T (u : Site) := q (place N w u) - p (place N w u)
  have hn (u : Site) : 0 ≤ T u := sub_nonneg.mpr (hp _)
  have he (u : Site) (hu : u ∈ plate r 0) :
      (place N w u).val = w + u ∧ (place N w u).val 0 = w 0 := by
    obtain ⟨hm,hz⟩ := mem_plate.mp hu
    rw [sub_zero] at hm
    rw [place_eq hq.room _ (Critical.Cut.box_subset (Nat.mul_le_mul_right r hl) hm),
      Pi.add_apply,hz,Pi.zero_apply,add_zero]
    exact ⟨rfl,rfl⟩
  refine dwell_sq_le hn ht ?_
  intro u hu hu' v hv hv'
  have hu₁ := he _ hu
  have hv₁ := he _ hv
  have hm := h (place N w u) ((mem_seen ..).mpr (sub_pos.mp hu'))
    (place N w v) ((mem_seen ..).mpr (sub_pos.mp hv')) hu₁.2 hv₁.2
  rwa [hu₁.1,hv₁.1,add_sub_add_left_eq_sub] at hm

theorem separate (hl : 3 ≤ L) (hq : Linear.Clear q w (L*r))
    (ht : t ≤ r) (hd : 0 < D) (he : 0 < ε) (a b : ↥(box N)) :
    let E := Chain.see (graph N) q a b
    let g := unit r
    let n := (t:ℝ)^2
    4*D*ε*g*n*E (large q w r) ≤
      4*D*ε^2*g^2*n*response (graph N) q a b +
        ε*n*E (fun p => large q w r p ^ 2) + D*E (small q w r t) +
        4*D^2*ε*g^2*n*(sample q a b (tight (w 0) t)ᶜ).toReal := by
  intro E g n
  let μ := Marked.law (graph N) q a b
  have : IsFiniteMeasure μ := Marked.law_finite _ _ _ hq.nonneg
  let V := {h : History ↥(box N) | h 0 ∈ event q (tight (w 0) t)ᶜ}
  have hm : MeasurableSet V := (measurable_event _ _).preimage (measurable_pi_apply 0)
  let W := V.indicator (fun _ => (1:ℝ))
  have hT : Integrable (fun h => large q w r (h 0)) μ :=
    Chain.integrable_end _ hq.nonneg a b continuous_large
  have h₂ : Integrable (fun h => ε*n * large q w r (h 0)^2) μ :=
    (Chain.integrable_end _ hq.nonneg a b (continuous_large.pow 2)).const_mul _
  have h₃ : Integrable (fun h => D * small q w r t (h 0)) μ :=
    (Chain.integrable_end _ hq.nonneg a b continuous_small).const_mul _
  have h₄ : Integrable (fun h => 4*D^2*ε*g^2*n*W h) μ :=
    ((integrable_const (1:ℝ)).indicator hm).const_mul _
  have h₁ : Integrable (fun _ => 4*D*ε^2*g^2*n) μ := integrable_const _
  have hn : 0 ≤ n := sq_nonneg _
  have hp : (∫ h, 4*D*ε*g*n*large q w r (h 0) ∂μ) ≤
      ∫ h, 4*D*ε^2*g^2*n + ε*n * large q w r (h 0)^2 +
        D * small q w r t (h 0) + 4*D^2*ε*g^2*n*W h ∂μ := by
    refine integral_mono_ae (hT.const_mul _) (((h₁.add h₂).add h₃).add h₄) ?_
    filter_upwards [Marked.law_bound (graph N) a b hq.nonneg] with h hh
    refine pointwise hd he hn (Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_
    by_cases hv : h ∈ V
    · exact .inr (Set.indicator_of_mem hv _)
    have ht' : seen q (h 0) ∈ tight (w 0) t :=
      not_not.mp (show ¬ seen q (h 0) ∉ tight (w 0) t from hv)
    exact .inl ⟨cover hl hq ht hh.2 ht',Set.indicator_of_notMem hv _⟩
  have h₁₂ : Integrable (fun h => 4*D*ε^2*g^2*n + ε*n * large q w r (h 0)^2) μ :=
    h₁.add h₂
  have h₁₂₃ : Integrable (fun h => 4*D*ε^2*g^2*n + ε*n * large q w r (h 0)^2 +
      D * small q w r t (h 0)) μ := h₁₂.add h₃
  rw [integral_add h₁₂₃ h₄,integral_add h₁₂ h₃,
    integral_add h₁ h₂,integral_const,smul_eq_mul,integral_const_mul,
    integral_const_mul,integral_const_mul,integral_const_mul] at hp
  have hm' : μ.real Set.univ = response (graph N) q a b := Marked.law_real _ _ _ hq.nonneg
  have hw : (∫ h, W h ∂μ) = μ.real V := by
    unfold W
    rw [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one]
  rw [hm',mul_comm (response _ _ _ _),hw] at hp
  rw [sample_law]
  exact hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Sheet
end
