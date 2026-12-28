module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Physical.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Physical.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Shell

/-! Build the separated set at an arbitrary large sampling radius.
The dyadic box radius is between one thirty-second and one sixteenth
of that radius. All comparisons remain at finite temperature and
the size of the sampling set is retained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Scaling.Thermal Scaling.Thermal.Length
open Filter XY NonGaussian
open Jump (tile mem_tile)
open Scaling.Collision.Fusion (A B)
open Arrival (place four)
open Scaling.Thermal.Length.Ratio
open Critical (slidingConstant slidingConstant_pos)
open Critical.Drop (axial)

private theorem leg_bound {e a u v K : ℝ} (he : 0 < e) (ha : 0 ≤ a) (hv : 0 < v)
    (hu : u ≤ 32^3 * v) (hk : a * 32^3 / e ≤ K) :
    a * u ≤ K * (e * v) := by
  refine (mul_le_mul_of_nonneg_left hu ha).trans ?_
  exact le_trans (mul_assoc ..).symm.le
    ((mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hk) hv.le).trans_eq (mul_assoc ..))

private theorem pair_bound {e a u v f b c K : ℝ} (he : 0 < e) (ha : 0 ≤ a)
    (hu : 0 < u) (hv : 0 < v) (hf : 0 < f) (hc : 0 < c)
    (h : u ≤ 32^3 * v) (hb : b ≤ f * c)
    (hk : a * 32^3 * f / e ≤ K) : a * u * b ≤ K * (e * v) * c := by
  have hh := mul_le_mul_of_nonneg_left hb (mul_nonneg ha hu.le)
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h ha) (mul_pos hf hc).le
  have h₂ := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hk) (mul_pos hv hc).le
  linarith only [hh,h₁,h₂]

private theorem mass_bound {e a t s n u v b c K : ℝ}
    (he : 0 < e) (ha : 0 < a) (hs : 0 < s) (ht : 0 < t) (hn : 0 ≤ n)
    (hu : 0 < u) (hv : 0 < v) (hb : 0 < b) (hc : 0 < c)
    (h₁ : v ≤ slidingConstant * u) (h₂ : c ≤ b)
    (h₃ : n ≤ 343 * t^3) (h₄ : t ≤ 32 * s)
    (hk : (343 * 32^3)^2 * e * slidingConstant / a ≤ K) :
    n^2 * (e * v) * c ≤ K * (a * s^6 * (u * b)) := by
  have hl := slidingConstant_pos
  have hh : n ≤ 343 * 32^3 * s^3 := h₃.trans
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le h₄ 3)
      (by norm_num : (0:ℝ) ≤ 343)).trans_eq (by ring))
  have h₀ := mul_le_mul (mul_le_mul (pow_le_pow_left₀ hn hh 2)
    (mul_le_mul_of_nonneg_left h₁ he.le) (mul_pos he hv).le (sq_nonneg _)) h₂ hc.le
    (by positivity)
  have h₅ := mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).mp hk)
    (show 0 ≤ s^6 * (u*b) by positivity)
  linarith only [h₀,h₅]

/-- A separated two-leg sum survives in a finite free box at any
dyadic subradius in the specified interval. The predicate on the
outer radius allows either mass-window or single-radius inputs. -/
def Retained (Q : Band → ℕ → Prop) (ρ F : ℝ) : Prop :=
  ∃ a > (0:ℝ), ∃ J L : ℕ, 16 ≤ L ∧ ∀ (β : Band) (j t : ℕ), J ≤ j →
    16 * 2^j ≤ t → t ≤ 32 * 2^j → Q β t →
    let ν := freeState (β:ℝ)
    let s := (2:ℕ)^j
    Charge.Regular (B ν) (-ρ) (enlarge ρ F) s →
    ∃ x ∈ box (s/4), a * (s:ℝ)^6 * (A ν s * B ν s) ≤
      ∑ u ∈ shell s, ∑ v ∈ shell s,
        Scaling.Collision.Fusion.Estimate.H (freeLaw β (box (L*s))) x u v

theorem retained_of {Q : Band → ℕ → Prop} {ρ F c : ℝ}
    (hρ : 0 ≤ ρ) (hh : ρ < 3) (hF : 1 ≤ F) (hc : 0 < c)
    (hl : ∀ (β : Band) (t : ℕ), 1 ≤ t → Q β t →
      c * A (freeState β) t ≤ axial (freeState β) t) : Retained Q ρ F := by
  obtain ⟨a,ha,J,L,hL,h⟩ := Shell.volume hρ hh (enlarge_one hρ hF)
    (show 0 < c / 32^3 by positivity)
  refine ⟨a,ha,J,L,hL,?_⟩
  intro β j t hj ht hT hm ν s hr
  have hs : 0 < s := by unfold s; positivity
  have hst : s ≤ t := (Nat.le_mul_of_pos_left s (by decide : 0 < 16)).trans ht
  refine h β j hj ?_ hr
  have he := density_smaller β hs hst hT
  rw [Nat.cast_ofNat] at he
  refine (mul_le_mul_of_nonneg_left he (show 0 ≤ c/32^3 by positivity)).trans ?_
  exact (show c/32^3 * (32^3 * A ν t) = c * A ν t by ring).trans_le
    ((hl β t (hs.trans_le hst) hm).trans ((Return.Active.band β).regular.axial_antitone hst))

theorem retained {ρ F c d : ℝ} (hρ : 0 ≤ ρ) (hh : ρ < 3)
    (hF : 1 ≤ F) (hc : 0 < c) (hd : Density d c) :
    Retained (fun β t => (t:ℝ) * m β ≤ d) ρ F :=
  retained_of hρ hh hF hc fun β t ht hm => hd β β.property t ht hm

theorem retained_inner {ρ F c : ℝ} (hρ : 0 ≤ ρ) (hh : ρ < 3)
    (hF : 1 ≤ F) (hc : 0 < c) : Retained (fun β t => Remote.Inner β c t) ρ F := by
  refine retained_of hρ hh hF hc ?_
  intro β t _ hi
  have hl : c * Weak.level β t ^ 2 ≤ axial (freeState β) t := by
    apply hi
    rw [Critical.mem_box_norm, Pi.norm_single, Int.norm_natCast]
    exact Nat.cast_le.mpr (by omega)
  rw [Weak.level_sq (in_band β.property)] at hl
  exact hl

theorem Retained.large_spread {Q : Band → ℕ → Prop} {ρ F e : ℝ}
    (h : Retained Q ρ F) (hρ : 0 ≤ ρ) (hh' : ρ < 3) (hF : 1 ≤ F)
    (he : 0 < e) :
    ∃ T ≥ (1:ℕ), ∃ R ≥ (6:ℕ), ∃ K₀ > (0:ℝ), ∀ K ≥ K₀, ∀ L ≥ R,
      ∀ (β : Band) (t : ℕ), T ≤ t → Q β t →
      Charge.Regular (B (freeState β)) (-ρ) F t →
      ∀ (N : ℕ) (w z : Site) (q : ↥(box N) → ℝ), Linear.Clear q (w+z) (L*t) →
      ∀ D ⊆ tile t z, (t:ℝ)^3 ≤ D.card → ∀ i ∈ D, ∃ V,
        Spread (freeGraph (in_band β.property).1.le (box N)) q D (place N w) (tile (2*t) z)
          K (e * A (freeState β) t) (B (freeState β) t) i V ∧
          FreeBounds β K (e * A (freeState β) t) (B (freeState β) t) i V := by
  have hf := enlarge_one hρ hF
  obtain ⟨a,ha,J,r,hr,hvol⟩ := h
  obtain ⟨U,hU,hupper⟩ := far_record hρ hh' hf
  obtain ⟨K₀,hK₀,h₁,h₂,h₃⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((eventually_ge_atTop (NearLeg.factor * 32^3 / e)).and
      ((eventually_ge_atTop (U * 32^3 * enlarge ρ F / e)).and
        (eventually_ge_atTop ((343 * 32^3)^2 * e * slidingConstant / a))))).exists
  refine ⟨16 * 2^(max 1 J), show 0 < 16 * (2:ℕ)^(max 1 J) by positivity, r + 4, by omega, K₀,hK₀,?_⟩
  intro K hK L hL β t ht hm hreg N w z q hq D hD hn i hi
  obtain ⟨j,hj,hs',ht'⟩ := dyadic ht
  let s := (2:ℕ)^j
  have hs : 0 < s := by unfold s; positivity
  have hst : s ≤ t := (Nat.le_mul_of_pos_left s (by decide : 0 < 16)).trans hs'
  obtain ⟨hb,hreg'⟩ := change_radius hρ β hs hst ht' hF hreg
  obtain ⟨x,hx,hx'⟩ := hvol β j t ((le_max_right ..).trans hj) hs' ht' hm hreg'
  have hh := hupper β j ((le_max_left ..).trans hj) hreg'
  obtain ⟨hg,hu⟩ := pointwise β hs hh (by omega : 6 ≤ L) hq (hD hi)
  have hs₀ := Return.Active.band β
  have hp := hs.trans_le hst
  have hs₁ := hs₀.A_pos hs
  have ht₁ := hs₀.A_pos hp
  have hm₀ := density_smaller β hs hst ht'
  rw [Nat.cast_ofNat] at hm₀
  have hleg := leg_bound he NearLeg.factor_pos.le ht₁ hm₀ (h₁.trans hK)
  have hpair := pair_bound he hU.le hs₁ ht₁
    (zero_lt_one.trans_le hf) (hs₀.amplitude_pos _) hm₀ hb (h₂.trans hK)
  refine ⟨wide s t z i,
    ⟨Finset.filter_subset _ _, coverage hs hs' hD hn i,
    fun u h => (hg u h).trans hleg, fun u h v h' => (hu u h v h').trans hpair, ?_⟩, ?_⟩
  · have hT : (t:ℝ) ≤ 32 * (s:ℝ) := by exact_mod_cast ht'
    refine (mass_bound he ha (Nat.cast_pos.mpr hs) (Nat.cast_pos.mpr hp)
      (Nat.cast_nonneg _) hs₁ ht₁ (hs₀.amplitude_pos s) (hs₀.amplitude_pos t)
      (density_larger β hs hst) (hs₀.amplitude_antitone hst)
      (sample_size hp hD) hT (h₃.trans hK)).trans ?_
    exact mul_le_mul_of_nonneg_left (hx'.trans (transfer (in_band β.property).1.le hr hL
      hs' hq (hD hi) hx)) (hK₀.trans_le hK).le
  · exact ⟨fun u h => (far_ordinary β hs (Finset.mem_filter.mp h).2).trans hleg,
      fun u h v h' => (hh i u v (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp h').2).trans hpair⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal
end
