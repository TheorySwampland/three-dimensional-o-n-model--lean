module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Weak.Peel

/-! Pad every positive mark with a dipole in the untouched cell.
The small off-diagonal estimate is used only between distinct centers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Weak

open Bridge.Arm StatisticalMechanics.PhaseDiagram XY
open Dipole.Label (cut cut_bound leg_cut label_remove labels_append)

open Dipole.Label (cut_cons)

variable {U δ : ℝ} {x y : Site} {J : State} {X T : List Site} {f : Site → Site}

def pad (f : Site → Site) (X : List Site) := labels X / labels (X.map f)

theorem add_dipole (hU : 0 ≤ U)
    (hy : ∀ z ∈ X, ∀ y ∈ X, J.pair z (f y) ≤ U)
    (hc : ∀ z ∈ X, J.pair (f x) (f z) ≤ δ * U)
    (hu : ∀ z ∈ X, J.pair z x ≤ U) :
    J.read (pad f X) * J.pair x (f x) ≤ J.read (pad f (x::X)) +
      X.length * (X.length.factorial * U^X.length * (δ*U)) := by
  let F := labels X / labels (X.map f)
  have hg := J.ginibre F (evaluation x / evaluation (f x))
  have hp := J.plain (F / (evaluation x / evaluation (f x))) (f x) X
    (x::X.map f) (by rw [labels_cons]; unfold F; apply Additive.ofMul.injective; simp only [ofMul_div,ofMul_mul]; abel)
  rw [cut_cons,J.pair_comm (f x)] at hp
  have he : F * (evaluation x / evaluation (f x)) = pad f (x::X) := by
    rw [pad,List.map_cons,labels_cons,labels_cons]
    unfold F
    apply Additive.ofMul.injective
    simp only [ofMul_div,ofMul_mul]
    abel
  rw [he,show J.read (evaluation x / evaluation (f x)) = J.pair x (f x) from rfl] at hg
  have hb : ∀ z T, (X.map f).Perm (z::T) →
      J.read (labels X / labels (x::T)) * J.pair (f x) z ≤
        X.length.factorial * U^X.length * (δ*U) := by
    intro z T hz
    obtain ⟨h₀,h₁⟩ := tail_of_perm hz
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h₀
    refine mul_le_mul (J.ordinary X (x::T) hU ?_ ?_) (hc b hb) (J.nonneg _) (by positivity)
    · simpa using hz.length_eq
    intro u hu' v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · exact hu _ hu'
    obtain ⟨c,hc',rfl⟩ := List.mem_map.mp (h₁ hv)
    exact hy _ hu' _ hc'
  have h := cut_bound hb
  rw [List.length_map] at h
  unfold F at hg hp
  conv_lhs => rw [pad]
  linarith only [hg,hp,h]

def small (m : ℕ) : ℝ := (4^m * (m+1:ℝ) * m.factorial)⁻¹

theorem small_pos (m : ℕ) : 0 < small m := by unfold small; positivity

theorem small_le {k m : ℕ} (hk : k < m) :
    (k:ℝ) * k.factorial * small m ≤ 1 / 4^(k+1) := by
  rw [small,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  rw [mul_comm (_ * _),← mul_assoc]
  have hu := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hk
  have hv : (k:ℝ) ≤ m+1 := by exact_mod_cast (by omega : k ≤ m+1)
  exact mul_le_mul (mul_le_mul hu hv (by positivity) (by positivity))
    (Nat.cast_le.mpr (Nat.factorial_le hk.le)) (by positivity) (by positivity)

theorem pad_lower {m : ℕ} (hU : 0 < U) (hn : X.Nodup) (hm : X.length ≤ m)
    (hd : ∀ z ∈ X, U/2 ≤ J.pair z (f z))
    (hp : ∀ z ∈ X, ∀ y ∈ X, J.pair z (f y) ≤ U)
    (hq : ∀ z ∈ X, ∀ y ∈ X, z ≠ y → J.pair z y ≤ U)
    (hc : ∀ z ∈ X, ∀ y ∈ X, z ≠ y → J.pair (f z) (f y) ≤ small m * U) :
    (U/4)^X.length ≤ J.read (pad f X) := by
  induction X with
  | nil => simp [pad,J.one]
  | cons x X ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp hn
    have hi (z : Site) (hz : z ∈ X) := List.mem_cons_of_mem x hz
    have he (z : Site) (hz : z ∈ X) : x ≠ z := fun h => hx (h.symm ▸ hz)
    rw [List.length_cons] at hm ⊢
    have hu := ih hn (by omega) (fun z hz => hd _ (hi z hz))
      (fun z hz y hy => hp _ (hi z hz) _ (hi y hy))
      (fun z hz y hy => hq _ (hi z hz) _ (hi y hy))
      (fun z hz y hy => hc _ (hi z hz) _ (hi y hy))
    have hl := mul_le_mul hu (hd x List.mem_cons_self) (by positivity) (J.nonneg _)
    have hg := add_dipole (J := J) (f := f) (x := x) hU.le
      (fun z hz y hy => hp _ (hi z hz) _ (hi y hy))
      (fun z hz => hc _ List.mem_cons_self _ (hi z hz) (he _ hz))
      (fun z hz => hq _ (hi z hz) _ List.mem_cons_self (he _ hz).symm)
    have ha := mul_le_mul_of_nonneg_right (small_le hm) (pow_pos hU (X.length+1)).le
    rw [div_pow] at hl ⊢
    rw [pow_succ,pow_succ (4:ℝ)] at ha ⊢
    field_simp at ha hl ⊢
    linarith only [hl,mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ U^X.length * U),
      mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ (4:ℝ)^X.length)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Weak
end
