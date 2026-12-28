module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Pad.Definition
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Give each positive label its own two-point weight. This allows the
matched endpoints to vary independently in their respective small cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Pad

open NonGaussian.Bridge.Arm StatisticalMechanics.PhaseDiagram XY
open NonGaussian.Relative.Weak (State pad small small_le tail_of_perm)
open NonGaussian.Dipole.Label (cut_cons cut_bound)

variable {J : State} {m : ℕ} {X : List Site} {f : Site → Site} {u : Site → ℝ}

private theorem weight_nonneg (hu : ∀ x, 0 ≤ u x) (X : List Site) :
    0 ≤ (X.map u).prod :=
  List.prod_nonneg (fun _ hy => by obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy; exact hu x)

private theorem ordinary (hu : ∀ x, 0 ≤ u x) (X N : List Site)
    (hn : X.length = N.length) (hp : ∀ x ∈ X, ∀ y ∈ N, J.pair x y ≤ 4 * u x) :
    J.read (labels X / labels N) ≤ X.length.factorial * 4^X.length * (X.map u).prod := by
  induction X generalizing N with
  | nil =>
    have he : N = [] := List.length_eq_zero_iff.mp hn.symm
    simp [he,J.one]
  | cons x X ih =>
    rw [List.length_cons] at hn
    refine (J.plain _ x X N rfl).trans ?_
    have hw := weight_nonneg hu X
    refine (cut_bound (C := (X.length.factorial:ℝ) * 4^X.length * (X.map u).prod *
      (4 * u x)) ?_).trans_eq ?_
    · intro y T he
      obtain ⟨hy,hs⟩ := tail_of_perm he
      have hh := he.length_eq
      rw [List.length_cons] at hh
      exact mul_le_mul (ih T (by omega) (fun z hz b hb =>
        hp z (List.mem_cons_of_mem x hz) b (hs hb))) (hp _ List.mem_cons_self _ hy)
        (J.nonneg _) (by positivity)
    · rw [← hn,List.length_cons,Nat.factorial_succ,Nat.cast_mul,pow_succ,
        List.map_cons,List.prod_cons]
      ring

private theorem insert {x : Site} (hm : X.length < m)
    (hu : ∀ x, 0 ≤ u x) (hd : J.pair x (f x) = 4 * u x)
    (hy : ∀ z ∈ X, ∀ y ∈ X, J.pair z (f y) ≤ 4 * u z)
    (hc : ∀ z ∈ X, J.pair (f x) (f z) ≤ small m * (4 * u x))
    (hx : ∀ z ∈ X, J.pair z x ≤ 4 * u z) :
    J.read (pad f X) * (4 * u x) ≤ J.read (pad f (x::X)) + u x * (X.map u).prod := by
  let F := labels X / labels (X.map f)
  have hg := J.ginibre F (evaluation x / evaluation (f x))
  have hp := J.plain (F / (evaluation x / evaluation (f x))) (f x) X
    (x::X.map f) (by
      rw [labels_cons]
      unfold F
      apply Additive.ofMul.injective
      simp only [ofMul_div,ofMul_mul]
      abel)
  rw [cut_cons,J.pair_comm (f x),hd] at hp
  have he : F * (evaluation x / evaluation (f x)) = pad f (x::X) := by
    rw [pad,List.map_cons,labels_cons,labels_cons]
    unfold F
    apply Additive.ofMul.injective
    simp only [ofMul_div,ofMul_mul]
    abel
  rw [he,show J.read (evaluation x / evaluation (f x)) = 4 * u x from hd] at hg
  have hw := weight_nonneg hu X
  have hb : ∀ z T, (X.map f).Perm (z::T) →
      J.read (labels X / labels (x::T)) * J.pair (f x) z ≤
        X.length.factorial * 4^X.length * (X.map u).prod * (small m * (4 * u x)) := by
    intro z T hz
    obtain ⟨h₀,h₁⟩ := tail_of_perm hz
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h₀
    refine mul_le_mul (ordinary hu X (x::T) ?_ ?_) (hc b hb) (J.nonneg _) (by positivity)
    · simpa using hz.length_eq
    intro v hv w hw'
    rcases List.mem_cons.mp hw' with rfl|hw'
    · exact hx _ hv
    obtain ⟨c,hc',rfl⟩ := List.mem_map.mp (h₁ hw')
    exact hy _ hv _ hc'
  have ht := cut_bound hb
  rw [List.length_map] at ht
  have hh := mul_le_mul_of_nonneg_right
    ((le_div_iff₀ (by positivity)).mp (small_le hm)) (mul_nonneg (hu x) hw)
  rw [pow_succ] at hh
  unfold F at hg hp
  conv_lhs => rw [pad]
  linarith only [hg,hp,ht,hh]

/-- Row-dependent dipole bound with a fixed relative allowance for the crossed term. -/
theorem weighted (hn : X.Nodup) (hm : X.length ≤ m)
    (hu : ∀ x, 0 ≤ u x) (hd : ∀ x ∈ X, J.pair x (f x) = 4 * u x)
    (hp : ∀ z ∈ X, ∀ y ∈ X, J.pair z (f y) ≤ 4 * u z)
    (hq : ∀ z ∈ X, ∀ y ∈ X, z ≠ y → J.pair z y ≤ 4 * u z)
    (hc : ∀ z ∈ X, ∀ y ∈ X, z ≠ y → J.pair (f z) (f y) ≤ small m * (4 * u z)) :
    (X.map u).prod ≤ J.read (pad f X) := by
  induction X with
  | nil => simp [pad,J.one]
  | cons x X ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp hn
    have hi (z : Site) (hz : z ∈ X) := List.mem_cons_of_mem x hz
    have he (z : Site) (hz : z ∈ X) : x ≠ z := fun h => hx (h.symm ▸ hz)
    rw [List.length_cons] at hm
    have ht := ih hn (by omega) (fun z hz => hd _ (hi z hz))
      (fun z hz y hy => hp _ (hi z hz) _ (hi y hy))
      (fun z hz y hy => hq _ (hi z hz) _ (hi y hy))
      (fun z hz y hy => hc _ (hi z hz) _ (hi y hy))
    have hg := insert hm hu (hd x List.mem_cons_self)
      (fun z hz y hy => hp _ (hi z hz) _ (hi y hy))
      (fun z hz => hc _ List.mem_cons_self _ (hi z hz) (he z hz))
      (fun z hz => hq _ (hi z hz) _ List.mem_cons_self (he z hz).symm)
    rw [List.map_cons,List.prod_cons]
    linarith only [hg,mul_le_mul_of_nonneg_left ht (hu x),
      mul_nonneg (hu x) (weight_nonneg hu X)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Pad
end
