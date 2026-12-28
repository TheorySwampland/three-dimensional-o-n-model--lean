module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Volume.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Inner
public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Local

/-! Choose the time cutoff before the deletion radius. A single
mark of the averaged window then has a large two-leg sum in the
smaller finite free graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Scaling.Thermal Scaling.Thermal.Length
open Filter XY
open Scaling.Collision.Fusion (A B)
open Scaling.Collision.Fusion.Estimate (H far)
open Critical.Drop (axial)
open Arrival (place)
open Scaling.Thermal.Length.Ratio

variable {β : Band} {s R : ℕ} {S : Finset Site} {δ C a P : ℝ}

/-- An ambient second moment with a common constant and the actual
number of marks. It need only hold eventually in the free volume. -/
def Ambient (β : Band) (s : ℕ) (S : Finset Site) (δ C : ℝ) : Prop :=
  ∀ u ∈ shell s, ∀ v ∈ shell s, δ * s ≤ dist u v → ∀ᶠ N : ℕ in atTop,
    second (freeGraph (in_band β.property).1.le (box N)) 1 S (place N 0)
      (place N 0 u) (place N 0 v) ≤
      C * (S.card:ℝ)^2 * A (freeState β) s * B (freeState β) s ^ 2

theorem shell_size (hs : 0 < s) :
    ((shell s).card:ℝ)^2 ≤ 17^6 * (s:ℝ)^6 := by
  have h := (Nat.cast_le.mpr (Finset.card_le_card
    (show shell s ⊆ box (8*s) from Finset.sdiff_subset))).trans
      (StatisticalMechanics.Stiffness.Compact.box_card_le 8 hs)
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) h 2).trans_eq (by ring)

private theorem payment {t n m g b τ : ℝ} (hn : 0 < n)
    (hg : 0 < g) (hb : 0 < b) (hC : 0 < C) (hp : 0 < P)
    (he : 2 * 17^6 * C = P * a)
    (hm : m^2 ≤ 17^6 * t^6) (hτ : τ ≤ C / (4 * P^2) * g) :
    m^2 * (C * n^2 * g * b^2 + 4 * (P * n * b)^2 * τ) ≤
      P * n * b * (n * (a * t^6 * (g * b))) := by
  have h₁ : 4 * (P * n * b)^2 * τ ≤ C * n^2 * g * b^2 :=
    (mul_le_mul_of_nonneg_left hτ (by positivity)).trans_eq (by field_simp)
  refine (mul_le_mul_of_nonneg_left (add_le_add_right h₁ _) (sq_nonneg m)).trans ?_
  refine (mul_le_mul_of_nonneg_right hm (by positivity)).trans_eq ?_
  linarith only [congrArg (fun z : ℝ => z * t^6 * n^2 * g * b^2) he]

theorem Ambient.retain (h : Ambient β s S δ C) (hs : 0 < s)
    (hs' : S.Nonempty) (hS : S ⊆ box (s/4))
    (hC : 0 < C) (hp : 0 < P) (he : 2 * 17^6 * C = P * a) (hR : 16*s ≤ R)
    (hτ : 12 * axial (freeState β) R ≤ C / (4 * P^2) * A (freeState β) s)
    (hl : a * (s:ℝ)^6 * (A (freeState β) s * B (freeState β) s) ≤
      ∑ u ∈ box (5*s/2), ∑ v ∈ box (5*s/2), apart (δ * s) (freeState β) (far s) u v) :
    ∃ x ∈ S, a/2 * (s:ℝ)^6 * (A (freeState β) s * B (freeState β) s) ≤
      ∑ u ∈ shell s, ∑ v ∈ shell s, H (freeLaw β (box R)) x u v := by
  have hn : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs')
  have hg := (Return.Active.band β).A_pos hs
  have hb := (Return.Active.band β).amplitude_pos s
  let d := P * (S.card:ℝ) * B (freeState β) s
  have hd : 0 < d := mul_pos (mul_pos hp hn) hb
  have hh := Finset.sum_le_sum (s := shell s) fun u hu =>
    Finset.sum_le_sum (s := shell s) fun v hv => keep_apart β hS hR hu hv hd.le
      (mul_nonneg (mul_nonneg (mul_nonneg hC.le (sq_nonneg _)) hg.le) (sq_nonneg _))
      (h u hu v hv)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hh
  have ht := mul_le_mul_of_nonneg_left (sample_lower hs hS hl) (mul_pos two_pos hd).le
  have hc := payment hn hg hb hC hp he (shell_size hs) hτ
  refine Finset.exists_le_of_sum_le (f := fun _ =>
    a/2 * (s:ℝ)^6 * (A (freeState β) s * B (freeState β) s)) hs' ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have eq : (∑ x ∈ S, ∑ u ∈ shell s, ∑ v ∈ shell s, H (freeLaw β (box R)) x u v) =
      ∑ u ∈ shell s, ∑ v ∈ shell s, ∑ x ∈ S, H (freeLaw β (box R)) x u v := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [eq]
  apply le_of_mul_le_mul_left _ hd
  unfold d at *
  linarith only [ht,hh,hc]

theorem retain_uniform {D c F : ℝ} (hF : 1 ≤ F)
    (hc : 0 < c) (hd : Density D c) :
    ∃ δ > (0:ℝ), ∃ a > (0:ℝ), ∃ J : ℕ, ∀ C > (0:ℝ), ∃ L : ℕ, 16 ≤ L ∧ ∀ (β : Band) (j : ℕ), J ≤ j → (2:ℝ)^j * m β ≤ D →
      let ν := freeState (β:ℝ)
      let s := (2:ℕ)^j
      NonGaussian.Charge.Regular (B ν) (-Mark.slope) F s →
      ∀ S : Finset Site, S.Nonempty → S ⊆ box (s/4) → Ambient β s S δ C →
      ∃ x ∈ S, a * (s:ℝ)^6 * (A ν s * B ν s) ≤
        ∑ u ∈ shell s, ∑ v ∈ shell s, H (freeLaw β (box (L*s))) x u v := by
  obtain ⟨δ,hδ,a,ha,J,hh⟩ := witnesses hF hc hd
  refine ⟨δ,hδ,a/2,half_pos ha,J,?_⟩
  intro C hC
  let P := 2 * 17^6 * C / a
  have hp : 0 < P := by unfold P; positivity
  obtain ⟨L,_,hl⟩ := Remote.enlargement (show 0 < 2 * (C / (4 * P^2)) by positivity)
  refine ⟨max 16 L,le_max_left ..,?_⟩
  intro β j hj hm ν s hr S hs hS h
  have ht : 0 < s := by unfold s; positivity
  refine h.retain ht hs hS hC hp (div_mul_cancel₀ _ ha.ne').symm
    (Nat.mul_le_mul_right s (le_max_left ..)) ?_ (hh β j hj hm hr)
  have e := hl _ (le_max_right 16 L) β s ht
  rw [Weak.level_sq (in_band β.property), mul_div_cancel_left₀ _ two_ne_zero] at e
  exact e

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal
end
