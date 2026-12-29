module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Energy.Change
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Energy.Reading
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The feedback of a sum of translated local energies. The count of
translates near the test costs only polynomial factors and the
temporal rate does not depend on the energy. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback

open Finset MeasureTheory NonGaussian Reference
open Critical (mem_box_norm)
open Meet.Reading (positive project record)
open Meet.Restart
open Meet.Taylor (table)
open Real (conjExponent exp)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos mem_move_box)
open Gain.Interior (Interval pairing shell outside)
open StatisticalMechanics (moveIndex)
open scoped Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

theorem place_moment {q : Letters A} (hQ : Homogeneous q) (hq : ∀ S x, 0 < entries q S x)
    {W : Finset Site} {l k : ℕ} {v : Site} (h : StatisticalMechanics.move v (box l) ⊆ W) (hk : 0 < k)
    (w : ∀ r, Word A r → ℝ) :
    (table q hq W).mean (fun x => |w l (project h x ∘ moveIndex v (box l))|^k) =
      layer_size q k w l^k :=
  (mean_lift hq h (fun y => |w l (y ∘ moveIndex v (box l))|^k)).trans
    ((translated_mean hQ hq v (box l) (fun y => |w l y|^k)).trans (word_moment hq (box l) (w l) hk))

private theorem beyond {n r s l : ℕ} {v : Site} (hv : v ∈ box (3*Tree.combine s r/4))
    (hl : l ≤ Tree.combine s r/16) (h : ((Tree.combine n r+l:ℕ):ℝ) < ‖v‖) :
    n ≤ s ∧ StatisticalMechanics.move v (box l) ⊆ shell r n s := by
  have hlt : Tree.combine n r+l < 3*Tree.combine s r/4 := by
    exact_mod_cast h.trans_le (mem_box_norm.mp hv)
  constructor
  · by_contra hs
    have := Nat.mul_le_mul_right (width r) (show s ≤ n by omega)
    unfold Tree.combine at hlt
    omega
  intro i hi
  refine mem_sdiff.mpr ⟨energy_support hl hv hi,fun hi' => ?_⟩
  have h₁ := (mem_move_box ..).mp hi
  have h₂ := mem_box_norm.mp hi'
  have h₃ : ‖v‖ ≤ ‖i‖+‖i-v‖ := by
    have := norm_sub_le i (i-v)
    rwa [sub_sub_cancel] at this
  push_cast at h
  linarith only [h,h₁,h₂,h₃]

theorem energy_bound {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), ∃ L₀ : ℕ, ∀ k : ℕ, 2 ≤ k → ∃ ω > (0:ℝ), ∀ r : ℕ, ∃ C > (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {N s t i j a : ℕ} {K : Channel (width r) A} {p q : ℕ → Letters A} {κ ε d : ℝ}
      (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (I : Interval ν hc κ ε L₀ t j a d p q)
      (h : N ≤ s) (f : Word A N → ℝ),
      (0:Site) ∉ K.cell → 0 < r → ε ≤ η → i < t → 2*N ≤ s → i ≤ s → 4 ≤ s →
      mixtureMoment (record (p 0) (q 0) (box N)) (conjExponent (k:ℝ)) f ≤ 1 →
      Homogeneous (q i) → ∀ w : (∀ l, Word A l → ℝ),
      |pairing hc (positive (I.right i) hκ) s (Spatial.clipped hc hκ I.right h f i)
        (energy w (Tree.combine s r))| ≤
        C*(1+(N:ℝ))^4*exp (-(ω*i))*
          ∑ l ∈ range (Tree.combine s r/16+1), (1+(l:ℝ))^3*layer_size (q i) (2*k) w l := by
  obtain ⟨η,hη,L₀,hdecay⟩ := decay hν
  refine ⟨η,hη,L₀,fun k hk => ?_⟩
  obtain ⟨C₁,hC₁,ω,hω,hd⟩ := hdecay k hk
  refine ⟨ω/2,by positivity,fun r => ?_⟩
  obtain ⟨C₂,hC₂,hcount⟩ := count_price hω r
  refine ⟨C₂*C₁,by positivity,?_⟩
  intro A _ _ _ _ N s t i j a K p q κ ε d hc hκ I h f ho hr hε hi hN his hs hf hQ w
  obtain ⟨hnear,hfar⟩ := hd hc hκ I h f ho hr hε hi hN his hs hf
  let hq := positive (I.right i) hκ
  let X := Spatial.clipped hc hκ I.right h f i
  let n₀ := Tree.combine s r
  let U := box (3*n₀/4)
  let S := range (n₀/16+1)
  have hS (l : ↥S) : l.val ≤ n₀/16 := Nat.lt_succ_iff.mp (mem_range.mp l.property)
  let G (l : ↥S) (u : ↥U) (x : Word A n₀) := w l.val (energy_word (energy_support (hS l) u.property) x)
  have he : energy w n₀ = ∑ l : ↥S, ∑ u : ↥U, G l u := by
    funext x
    simp only [Finset.sum_apply]
    rfl
  let E (l : ℕ) := C₁*layer_size (q i) (2*k) w l
  have hl (l : ℕ) : 0 ≤ layer_size (q i) (2*k) w l := lpNorm_nonneg
  have hE (l : ℕ) : 0 ≤ E l := mul_nonneg hC₁.le (hl l)
  have hrow (l : ↥S) : ∑ u : ↥U, |pairing hc hq s X (G l u)| ≤
      C₂*(1+(N:ℝ))^4*(1+(l.val:ℝ))^3*exp (-(ω/2*i))*E l.val := by
    let b (v : Site) := if hv : v ∈ U then |pairing hc hq s X (G l ⟨v,hv⟩)| else 0
    have hb : ∑ u : ↥U, |pairing hc hq s X (G l u)| = ∑ v ∈ U, b v := by
      rw [← sum_coe_sort U b]
      refine sum_congr rfl fun u _ => ?_
      change _ = if hv : u.val ∈ U then |pairing hc hq s X (G l ⟨u.val,hv⟩)| else 0
      rw [dite_eq_left u.property]
    rw [hb]
    refine hcount N i l.val U b (E l.val) (hE _) ?_ ?_
    · intro v hv
      change (if hv : v ∈ U then |pairing hc hq s X (G l ⟨v,hv⟩)| else 0) ≤ _
      rw [dite_eq_left hv]
      refine (hnear _ _ (hl _) (place_moment hQ hq _ (by omega) w).le).trans_eq ?_
      unfold E
      ring
    · intro v hv n h₁ h₂ h₃ h₄
      obtain ⟨hns,hsub⟩ := beyond hv (hS l) h₄
      change (if hv : v ∈ U then |pairing hc hq s X (G l ⟨v,hv⟩)| else 0) ≤ _
      rw [dite_eq_left hv]
      refine (hfar n (fun y => w l.val (project hsub y ∘ moveIndex v (box l.val))) _ h₁ h₂ hns h₃
        (hl _) (place_moment hQ hq hsub (by omega) w).le).trans_eq ?_
      unfold E
      ring
  rw [he,pairing_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hrow' (l : ↥S) : |pairing hc hq s X (∑ u : ↥U, G l u)| ≤
      C₂*(1+(N:ℝ))^4*(1+(l.val:ℝ))^3*exp (-(ω/2*i))*E l.val := by
    rw [pairing_sum]
    exact (abs_sum_le_sum_abs _ _).trans (hrow l)
  refine (sum_le_sum fun l _ => hrow' l).trans ?_
  rw [sum_coe_sort S fun l : ℕ => C₂*(1+(N:ℝ))^4*(1+(l:ℝ))^3*exp (-(ω/2*i))*E l,mul_sum]
  exact (sum_congr rfl fun l _ => by unfold E; ring).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback
