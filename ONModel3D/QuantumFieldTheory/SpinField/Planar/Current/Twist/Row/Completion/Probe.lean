module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Completion.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Source.Remove

/-! On a fixed periodic graph a strict ordinary visit inequality
provides an actual test with a single source. The source strength
is fixed and the remaining ghost clock may be arbitrarily small. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Completion

open Filter NonGaussian StatisticalMechanics
open PhaseDiagram.Threshold (Side Cube)
open Scaling.Thermal.Length
open Bridge (response response_nonneg)
open Region (place)
open Weak (level)
open scoped Topology

variable {P : Side} {l s : ℕ} {o a b : Cube P} {K M : ℝ}

theorem probe (hM : 0 ≤ M) (hm : ∀ i ∈ ball (3*s) o, response (Region.graph P) 1 b i ≤ M)
    (h : K * M < (Arrival.visit (Region.graph P) 1 a b (fun i => i ∈ ball s o)).toReal *
      level betaChi s ^ 2) {δ : ℝ} (hδ : 0 < δ) :
    let G := Source.added (Region.graph P) b
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ f > (0:ℝ), f ≤ δ * Real.sqrt t ∧
      (∀ i ∈ ball (3*s) o, response G (Source.table 1 t) (some i) none ≤ f) ∧
      K * f < (Weak.reach G (Source.table 1 t) (some a) none
        (Source.physical (fun i => i ∈ ball s o))).toReal * level betaChi s ^ 2 := by
  have hn : ¬ Source.Probe (Region.graph P) 1 a b (fun i => i ∈ ball s o)
      (fun i => i ∈ ball (3*s) o) (level betaChi s^2) K :=
    fun hp => h.not_ge (hp.remove zero_le_one (sq_nonneg _) hM hm)
  unfold Source.Probe at hn
  push Not at hn
  exact hn δ hδ

theorem witness (hl : 4 ≤ l) (hs : 1 ≤ s)
    (ha : a ∉ ball (l*s) o) (hb : b ∉ ball (l*s) o)
    (hM : 0 ≤ M) (hm : ∀ i ∈ ball (3*s) o, response (Region.graph P) 1 b i ≤ M)
    (h : K * Jump.mean (Region.graph P) 1 (place o) (box (3*s)) a * M <
      (Arrival.visit (Region.graph P) 1 a b (fun i => i ∈ ball s o)).toReal *
        level betaChi s ^ 2) : Region.Witness P l s K := by
  have hp := Weak.level_pos (in_band critical.property) hs
  have h₀ : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have h₁ : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨t,ht,hu,f,hf,hf',hcap,hbad⟩ := (h₀.and (h₁.and (probe hM hm h hp))).exists
  have hS : Disjoint {b} (ball (l*s) o) := Finset.disjoint_singleton_left.mpr hb
  have hq : Fresh (ball (l*s) o) 1 := ⟨zero_le_one,le_rfl,fun _ _ => rfl⟩
  refine ⟨o,{b},hS,1,hq,a,ha,?_,1,zero_le_one,t,ht,hu.le,f,hf,hf',hcap,hbad⟩
  have hf₀ : 0 ≤ Jump.mean (Region.graph P) 1 (place o) (box (3*s)) a :=
    div_nonneg (Finset.sum_nonneg fun _ _ => response_nonneg ..) (Nat.cast_nonneg _)
  have hu₀ := Region.finite P (by omega : 1 ≤ l) s o {b} hS 1 hq a ha 1 zero_le_one
    t ht hu.le f hf hf' hcap
  exact lt_of_le_of_ne hf₀ (fun he => by
    rw [← he,mul_zero,zero_mul] at hu₀ hbad
    exact hbad.not_ge hu₀)

variable {T : ℕ} {x : Site}

theorem cap (hl : 4 ≤ l) (hs : 1 ≤ s) (hT : s ≤ T)
    (hf : Jump.full (Region.graph P) 1 (place o) betaChi T)
    (hx : x ∈ box (3*T)) (hx' : x ∉ box (l*s)) :
    ∀ i ∈ ball (3*s) o, response (Region.graph P) 1 (place o x) i ≤
      (2 * Critical.pointDecayConstant) * level betaChi s ^ 2 := by
  intro i hi
  have hm := Region.mem_iff.mp hi
  have hu := hf x hx _ (Critical.Cut.box_subset (Nat.mul_le_mul_left 3 hT) hm)
  rw [Region.place_position] at hu
  refine hu.trans (far_upper hs ?_)
  intro he
  have hh := norm_le_norm_sub_add x (Region.position o i)
  rw [norm_sub_rev] at hh
  exact hx' (Critical.mem_box_norm.mpr (hh.trans
    ((add_le_add (Critical.mem_box_norm.mp he) (Critical.mem_box_norm.mp hm)).trans
      (by exact_mod_cast (show s + 3*s ≤ l*s by have := Nat.mul_le_mul_right s hl; omega)))))

theorem mean_cap (hp : 2*(3*s) < P.val)
    (ha : ∀ i ∈ ball (3*s) o, response (Region.graph P) 1 a i ≤ M) :
    Jump.mean (Region.graph P) 1 (place o) (box (3*s)) a ≤ M := by
  have hd : 0 < ((box (3*s)).card:ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0,by simp [Critical.mem_box_norm]⟩)
  unfold Jump.mean
  rw [div_le_iff₀ hd,mul_comm M,← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun _ h => ha _ (Region.place_mem hp o h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Completion
