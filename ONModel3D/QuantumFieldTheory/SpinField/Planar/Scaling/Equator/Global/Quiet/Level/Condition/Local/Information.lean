module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Local.Second
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Ghost.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The conditional information of two white tables near two distant
sites in a positive field. Pins, a third table and the common spin are
given. The bound is a power of the largest mass of walks from one table
to the other that miss all pins, with polynomial costs. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open NonGaussian (betaChi boxSum)
open NonGaussian.Threshold (betaChi_pos boxSum_pos)
open NonGaussian.Bridge NonGaussian.Bridge.Prediction
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open Thermal.Dose (arm)
open Equator.Window.Prediction (Profile Profile.tolerance)
open Equator.Window.Ramp (Panel)
open Equator.Window.Ramp.White (Tag labels)
open Equator.Window.Bridge
open UniqueCFT.Entropy (cmi)

variable {μ : ProbabilityMeasure (SpinConfiguration 2)} {Λ S U V : Finset Site}
    {C ν m T N H p Q : ℝ} {G : ℕ → ℝ} {r n : ℕ} {L R : Panel} {D : Finset Tag} {c d : Site}

private theorem near {c a : Site} {s t u : ℕ} (h : a ∈ move c (box s)) (hs : s + t ≤ u) :
    move a (box t) ⊆ move c (box u) := fun z hz => by
  rw [in_cube] at h hz ⊢
  have : (s:ℝ) + t ≤ u := by exact_mod_cast hs
  linarith only [dist_triangle z a c,h,hz,this]

/-- The data near the two sites: a common envelope, a weak field, and
room inside the volume. -/
structure Near (μ : ProbabilityMeasure (SpinConfiguration 2)) (Λ : Finset Site) (f : ↥Λ → ℝ)
    (G : ℕ → ℝ) (C ν N m : ℝ) (r : ℕ) (c : Site) : Prop where
  profile : Profile G C ν
  arm : ∀ t ≤ r, arm betaChi (box t) 0 + m/2 * boxSum μ t ≤ G t
  unit : ((r:ℝ)+1)^3 * G r^2 ≤ N * boxSum μ r
  room : move c (box (3*r+1)) ⊆ Λ
  weak : ∀ z : ↥Λ, z.val ∈ move c (box (3*r)) → f z ≤ m

theorem ghost_information_of_weights (hμ : IsFreeBoundaryState betaChi μ) (o : ↥Λ) {f : ↥Λ → ℝ} (hf : 0 ≤ f)
    (hc : Near μ Λ f G C ν N m r c) (hd : Near μ Λ f G C ν N m r d)
    (hr : 1 ≤ r) (hn : 2 ≤ n) (ht : 0 ≤ T) (hs : 2 * (6*T*N) * C^2 ≤ Profile.tolerance C ν * n)
    (hdist : 6*(r:ℝ) + 1 < dist c d) (hS : o.val ∈ S) (hSΛ : S ⊆ Λ)
    (hQ : 0 ≤ Q) (hroot : ∀ {a : Site} {F : Finset Site}, F ⊆ move a (box (2*r)) →
      ∑ x ∈ F, root r S x ^ 13 ≤ (125 + 4500*Q) * (r:ℝ)^3)
    (hL : L.Fits U T) (hU : U ⊆ move c (box (2*r))) (hR : R.Fits V T) (hV : V ⊆ move d (box (2*r)))
    (hD : Limited D T) (hDΛ : ∀ j ∈ D, j.1 ∈ Λ) (h₁ : Disjoint D (tags L)) (h₂ : Disjoint D (tags R))
    (hh : 1 ≤ H) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : ∀ a b : ↥Λ, a.val ∈ U → b.val ∈ V →
      (misses (ghost betaChi_pos.le o hf) (observedSites Λ S) a b).toReal ≤
        256 * expense C n ^ 2 * G r ^ 2 * p) (σ₀ : SpinConfiguration 2) :
    cmi (Equator.Window.Ramp.White.H (graphLaw (ghost betaChi_pos.le o hf) σ₀) (boxSum μ r))
      L.read (labels S D) R.read ≤
        512 * (T*N)^2 * expense C n^2 * (125 + 4500*Q)^2 * (H^25 * p + 2/H) := by
  let X := boxSum μ r
  let g := ghost betaChi_pos.le o hf
  let P := observedSites Λ S
  have hX : 0 < X := boxSum_pos hμ r
  have hG := hc.profile.pos r
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hR3 : 0 < ((r:ℝ)+1)^3 * G r^2 := by positivity
  have hN : 0 < N := (pos_iff_pos_of_mul_pos (hR3.trans_le hc.unit)).mpr hX
  have hsub {c : Site} : move c (box (2*r)) ⊆ move c (box (3*r+1)) := fun z hz => by
    rw [in_cube] at hz ⊢
    refine hz.trans ?_
    exact_mod_cast (show 2*r ≤ 3*r+1 by omega)
  have l : L.support ⊆ Λ := hL.1.trans (hU.trans (hsub.trans hc.room))
  have u : R.support ⊆ Λ := hR.1.trans (hV.trans (hsub.trans hd.room))
  have hside {a b : Site} (ha : a ∈ move c (box (2*r))) (hb : b ∈ move d (box (2*r))) :
      2*(r:ℝ) + 1 < dist a b := by
    rw [in_cube] at ha hb
    push_cast at ha hb
    rw [dist_comm] at ha
    linarith only [dist_triangle c a d,dist_triangle a b d,ha,hb,hdist]
  have he : Disjoint L.support R.support := disjoint_left.mpr fun a ha hb => by
    have := hside (hU (hL.1 ha)) (hV (hR.1 hb))
    rw [dist_self] at this
    linarith only [this,hr']
  rw [cmi_excess _ _ (Equator.Window.Ramp.read_disjoint he),← tags_read,← tags_read]
  rw [excess_eq (Layout.of_table D X hDΛ) (Layout.of_panel L X l) (Layout.of_panel R X u) g σ₀ hSΛ
    h₁ h₂ (tags_apart he)]
  let B := table D X hDΛ
  let W := (125 + 4500*Q) * (r:ℝ)^3
  let M := 256 * expense C n^2
  have hz : 1 ≤ expense C n := expense_one hc.profile.one hn
  have hM : 0 ≤ M := by positivity
  have hpt (h k : ℝ) (hh₁ : h ∈ Set.Icc (0:ℝ) 1) (hk₁ : k ∈ Set.Icc (0:ℝ) 1)
      (i : ↥L.support × Fin 2) (j : ↥R.support × Fin 2) :
      ((panel L X l).amp i * (panel R X u).amp j)^2 *
        (reports l u B X h k).moment g P i.2 j.2
          ⟨i.1.val,l i.1.property⟩ ⟨j.1.val,u j.1.property⟩ 2 ≤
      (T/X)^2 * (M * (G r^2)^2) * (H^25 * p +
        2 * (root r S i.1.val * root r S j.1.val)^13 / H) := by
    let a : ↥Λ := ⟨i.1.val,l i.1.property⟩
    let b : ↥Λ := ⟨j.1.val,u j.1.property⟩
    have ha : a.val ∈ move c (box (2*r)) := hU (hL.1 i.1.property)
    have hb : b.val ∈ move d (box (2*r)) := hV (hR.1 j.1.property)
    have hprice (x : ↥Λ) : (reports l u B X h k).price x ≤ 6*T*N / (((r:ℝ)+1)^3 * G r^2) := by
      refine (reports_price l u B hX ht hL hR (table_price hDΛ hX hD) hh₁ hk₁ x).trans ?_
      rw [div_le_div_iff₀ hX hR3,mul_assoc (6*T)]
      exact mul_le_mul_of_nonneg_left hc.unit (by positivity)
    have h₃ := ghost_second (S := S) (p := p) (H := H) hμ hc.profile hc.arm o hf hS (reports l u B X h k)
      (reports_nonneg l u B X h k fun _ => Real.sqrt_nonneg _)
      (show 0 ≤ 6*T*N by positivity) hprice hr hn hs hh hp hp' a b
      ((near ha (by omega)).trans hc.room) ((near hb (by omega)).trans hd.room)
      (fun z hz => hc.weak z (near ha (by omega) hz)) (fun z hz => hd.weak z (near hb (by omega) hz))
      (hside ha hb) (hq a b (hL.1 i.1.property) (hR.1 j.1.property)) i.2 j.2
    have h₄ : ((panel L X l).amp i * (panel R X u).amp j)^2 ≤ (T/X)^2 := by
      rw [mul_pow, sq (T / _)]
      exact mul_le_mul (panel_sq L _ l hX hL i) (panel_sq R _ u hX hR j)
        (sq_nonneg _) (div_nonneg ht hX.le)
    rw [mul_assoc ((T/X)^2)]
    exact mul_le_mul h₄ h₃ (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
  have hW : 0 ≤ W := by positivity
  have hcard {c : Site} {U : Finset Site} (hU : U ⊆ move c (box (2*r))) : (U.card : ℝ) ≤ W :=
    (site_count hr hU).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (by positivity))
  have hsum : ∑ x ∈ L.support, ∑ y ∈ R.support, (H^25 * p +
      2 * (root r S x * root r S y)^13 / H) ≤ W^2 * (H^25 * p + 2/H) := by
    have h₅ : (∑ x ∈ L.support, root r S x ^ 13) * (∑ y ∈ R.support, root r S y ^ 13) ≤ W*W :=
      mul_le_mul (hroot (hL.1.trans hU)) (hroot (hR.1.trans hV)) (sum_nonneg fun y _ =>
        pow_nonneg (zero_le_one.trans (root_one hr S y)) _) hW
    have h₆ : (L.support.card : ℝ) * R.support.card ≤ W*W :=
      mul_le_mul (hcard (hL.1.trans hU)) (hcard (hR.1.trans hV)) (Nat.cast_nonneg _) hW
    have h₇ : ∑ x ∈ L.support, ∑ y ∈ R.support, (H^25 * p +
        2 * (root r S x * root r S y)^13 / H) = (L.support.card : ℝ) * R.support.card * (H^25 * p) +
          2/H * ((∑ x ∈ L.support, root r S x ^ 13) * ∑ y ∈ R.support, root r S y ^ 13) := by
      have hy (x : Site) : ∑ y ∈ R.support, (H^25 * p + 2 * (root r S x * root r S y)^13 / H) =
          R.support.card * (H^25 * p) + 2/H * (root r S x ^ 13 * ∑ y ∈ R.support, root r S y ^ 13) := by
        rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_sum,mul_sum]
        exact congrArg _ (sum_congr rfl fun y _ => by ring)
      rw [sum_congr rfl fun x _ => hy x,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← sum_mul,
        mul_assoc (L.support.card : ℝ)]
    rw [h₇,sq,mul_add]
    refine add_le_add (mul_le_mul_of_nonneg_right h₆ (by positivity)) ?_
    rw [mul_comm (2/H)]
    exact mul_le_mul_of_nonneg_right h₅ (by positivity)
  have hbound := Channel.info_le B (panel L X l) (panel R X u) g P
    (D := 4 * ((T/X)^2 * (M * (G r^2)^2) * (W^2 * (H^25 * p + 2/H)))) fun h hh₁ k hk₁ => by
      unfold Channel.total
      refine (sum_le_sum fun i _ => sum_le_sum fun j _ => hpt h k hh₁ hk₁ i j).trans ?_
      simp only [← mul_sum]
      rw [site_pair_sum L.support R.support (fun x y => H^25 * p +
        2 * (root r S x * root r S y)^13 / H),mul_left_comm]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity)) (by norm_num)
  refine hbound.trans ?_
  have hu : (T/X)^2 * (G r^2)^2 * ((r:ℝ)^3)^2 ≤ (T*N)^2 := by
    have h₈ : T/X * G r^2 * (r:ℝ)^3 ≤ T*N := by
      rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hX,mul_assoc,mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ ht
      refine le_trans ?_ hc.unit
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith only []) _)
        (by positivity)
    calc
      _ = (T/X * G r^2 * (r:ℝ)^3)^2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h₈ 2
  calc
    _ = 2 * M * (125+4500*Q)^2 * (H^25 * p + 2/H) * ((T/X)^2 * (G r^2)^2 * ((r:ℝ)^3)^2) := by
      simp only [W]
      ring
    _ ≤ 2 * M * (125+4500*Q)^2 * (H^25 * p + 2/H) * (T*N)^2 :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ = _ := by
      simp only [M]
      ring

theorem ghost_information (hμ : IsFreeBoundaryState betaChi μ) (o : ↥Λ) {f : ↥Λ → ℝ} (hf : 0 ≤ f)
    (hc : Near μ Λ f G C ν N m r c) (hd : Near μ Λ f G C ν N m r d)
    (hr : 1 ≤ r) (hn : 2 ≤ n) (ht : 0 ≤ T) (hs : 2 * (6*T*N) * C^2 ≤ Profile.tolerance C ν * n)
    (hdist : 6*(r:ℝ) + 1 < dist c d) (hS : o.val ∈ S) (hSΛ : S ⊆ Λ)
    (hK : ∃ K : Finset (Site × Site), S = K.biUnion rect ∧ (K.card : ℝ) ≤ Q)
    (hL : L.Fits U T) (hU : U ⊆ move c (box (2*r))) (hR : R.Fits V T) (hV : V ⊆ move d (box (2*r)))
    (hD : Limited D T) (hDΛ : ∀ j ∈ D, j.1 ∈ Λ) (h₁ : Disjoint D (tags L)) (h₂ : Disjoint D (tags R))
    (hh : 1 ≤ H) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : ∀ a b : ↥Λ, a.val ∈ U → b.val ∈ V →
      (misses (ghost betaChi_pos.le o hf) (observedSites Λ S) a b).toReal ≤
        256 * expense C n ^ 2 * G r ^ 2 * p) (σ₀ : SpinConfiguration 2) :
    cmi (Equator.Window.Ramp.White.H (graphLaw (ghost betaChi_pos.le o hf) σ₀) (boxSum μ r))
      L.read (labels S D) R.read ≤
        512 * (T*N)^2 * expense C n^2 * (125 + 4500*Q)^2 * (H^25 * p + 2/H) := by
  obtain ⟨K,rfl,hk⟩ := hK
  refine ghost_information_of_weights hμ o hf hc hd hr hn ht hs hdist hS hSΛ
    ((Nat.cast_nonneg _).trans hk) ?_ hL hU hR hV hD hDΛ h₁ h₂ hh hp hp' hq σ₀
  intro a F hF
  exact (root_sum hr hF K).trans (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hk (by norm_num))) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition
end
