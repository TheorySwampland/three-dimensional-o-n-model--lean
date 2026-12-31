module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cylinder.Deform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Move the outer charge onto the two complementary cutoffs and shrink the cylinder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cylinder

open Filter Set MeasureTheory
open scoped Topology ContDiff

open QFTInfra.Foundation QFTInfra.CFT
open Planar.Stress (Tensor)
open Selection.Network.Eliminate.Origin.Cap.Traction.Flux (charge density enlarge Decays)

open Selection.Network.Eliminate.Origin.Cap.Traction.Flux
  (disc enlarge_smooth enlarge_one enlarge_compact)

variable {T : Point 2 → Tensor} {V : Point 2 → Point 2} {O : Set (Point 2)}
    {s q D b₀ b₁ L : ℝ}

private theorem integrable_of_constant (hv : Continuous V) (ho : Flat T V O)
    {f : Point 2 → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (he : ∀ y ∉ O, ∃ a : ℝ, f =ᶠ[𝓝 y] fun _ => a) :
    Integrable (density T V f) := by
  refine integrable_density hv hf hc fun y hy => ho.continuous y ?_
  by_contra hn
  obtain ⟨a,h⟩ := he y hn
  refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hy
  filter_upwards [h.eventually_nhds] with x hx
  rw [Filter.EventuallyEq.fderiv_eq hx,fderiv_const_apply,Pi.zero_apply]

private theorem near (hD : 0 < D) (hs : 64*D < s) (hq : s ≤ q)
    (h₀D : b₀ < D) (h₁s : b₁ < s/100) {y : Point 2} (hy : y ∉ outside s b₀ b₁) :
    ∃ a : ℝ, (enlarge D =ᶠ[𝓝 y] fun _ => a) ∧ (χ s q (s/50) =ᶠ[𝓝 y] fun _ => 1-a) ∧
      ‖y‖ < 2*s := by
  have hs' : 0 < s := by linarith
  have hq' := hs'.trans_le hq
  by_cases h : b₀ < ‖y‖
  · have he : dist y (s • QFTInfra.CFT.axis 2) < s/50 := by
      have h' : dist y (s • QFTInfra.CFT.axis 2) ≤ b₁ := le_of_not_gt fun h' => hy ⟨h,h'⟩
      linarith
    have he' : ∀ᶠ z in 𝓝 y, dist z (s • QFTInfra.CFT.axis 2) < s/50 :=
      (continuousAt_id.dist continuousAt_const).eventually (gt_mem_nhds he)
    refine ⟨0,?_,?_,?_⟩
    · filter_upwards [he'] with z hz
      have hz' : 2*D < ‖z‖ := by
        have ht : |z 2-s| ≤ dist z (s • QFTInfra.CFT.axis 2) := offset_le s z
        have hh : |z 2| ≤ ‖z‖ := norm_le_pi_norm z 2
        linarith [neg_le_abs (z 2 - s),le_abs_self (z 2)]
      refine disc.zero_of_le_dist ?_
      rw [dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hD).le]
      change 2 ≤ D⁻¹ * ‖z‖
      rw [le_inv_mul_iff₀ hD]
      linarith
    · filter_upwards [he'] with z hz
      have hz' : ‖transverse z‖ ≤ 4*q := by
        rw [← transverse_sub s]
        refine (transverse_le _).trans ?_
        rw [← dist_eq_norm]
        linarith
      rw [χ,panel,plateAt_one hq' hz',height_one (by positivity : 0 < s/50)
        ((offset_le s z).trans hz.le)]
      ring
    · have hn := norm_le_norm_sub_add y (s • QFTInfra.CFT.axis 2)
      rw [← dist_eq_norm,norm_smul,QFTInfra.CFT.axis,Pi.norm_single,norm_one,mul_one,
        Real.norm_of_nonneg hs'.le] at hn
      unfold QFTInfra.CFT.axis at he
      linarith
  · have he : ‖y‖ < D := (not_lt.mp h).trans_lt h₀D
    refine ⟨1,enlarge_one hD he,?_,by linarith⟩
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds he)] with z hz
    have ht : |z 2| ≤ ‖z‖ := norm_le_pi_norm z 2
    have ht' : 9*(s/50)/8 ≤ |z 2-s| := by
      linarith [le_abs_self (z 2),neg_le_abs (z 2-s)]
    rw [χ,panel,height_zero (by positivity : 0 < s/50) ht',mul_zero,sub_self]

theorem balance_data (hD : 0 < D) (hs : 64*D < s) (hq : s ≤ q)
    (h₀D : b₀ < D) (h₁s : b₁ < s/100) (hV : Continuous V)
    (hlim : Tendsto (fun L => charge T V (enlarge L)) atTop (𝓝 0))
    (ho : Flat T V (outside s b₀ b₁))
    (hu : ∀ d, 0 < d → d ≤ s/50 → Flat T V (upper s d))
    (hl : ∀ d, 0 < d → d ≤ s/50 → Flat T V (lower s d)) (n : ℕ) :
    Integrable (density T V (χ s q (depth s n))) ∧
    charge T V (enlarge D) + charge T V (χ s q (depth s n)) = 0 := by
  have hs' : 0 < s := by linarith
  have hq' := hs'.trans_le hq
  have hd : 0 < s/50 := by positivity
  have h := fun y (hy : y ∉ outside s b₀ b₁) => near hD hs hq h₀D h₁s hy
  have hi := integrable_of_constant hV ho (enlarge_smooth D) (enlarge_compact hD)
    (fun y hy => (h y hy).imp fun _ ha => ha.1)
  have hj := integrable_of_constant hV ho (smooth s q hd) (compact s hq' hd) (by
    intro y hy
    obtain ⟨a,_,he,_⟩ := h y hy
    exact ⟨1-a,he⟩)
  have hbase : charge T V (enlarge D) + charge T V (χ s q (s/50)) = 0 := by
    refine tendsto_nhds_unique tendsto_const_nhds (hlim.congr' ?_)
    filter_upwards [eventually_gt_atTop (2*s)] with L hL
    have hp : 0 < L := by linarith
    have hk := integrable_of_constant hV ho (enlarge_smooth L) (enlarge_compact hp)
      (fun y hy => ⟨1,enlarge_one hp (by
        obtain ⟨_,_,_,hy'⟩ := h y hy
        exact hy'.trans hL)⟩)
    have hzero := ho.zero (((enlarge_smooth L).sub (enlarge_smooth D)).sub (smooth s q hd))
      (((enlarge_compact hp).sub (enlarge_compact hD)).sub (compact s hq' hd)) (by
        intro y hy
        by_contra hn
        obtain ⟨a,ha,hb,hy'⟩ := h y hn
        refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hy
        filter_upwards [ha,hb,enlarge_one hp (hy'.trans hL)] with x hx hx' hx''
        simp only [Pi.zero_apply,hx,hx',hx'',sub_self])
    have hk' := charge_sub (enlarge_smooth L) (enlarge_smooth D) hk hi
    change charge T V (enlarge L - enlarge D - χ s q (s/50)) = 0 at hzero
    rw [(charge_sub (f := enlarge L - enlarge D) ((enlarge_smooth L).sub (enlarge_smooth D)) (smooth s q hd) hk'.1 hj).2,
      hk'.2] at hzero
    linarith only [hzero]
  suffices ∀ k, Integrable (density T V (χ s q (depth s k))) ∧
      charge T V (χ s q (depth s k)) = charge T V (χ s q (s/50)) by
    exact ⟨(this n).1,by rw [(this n).2,hbase]⟩
  intro k
  induction k with
  | zero =>
    rw [show depth s 0 = s/50 by simp [depth]]
    exact ⟨hj,rfl⟩
  | succ k ih =>
    have hpos := depth_pos hs' k
    have hle := depth_le hs' k
    have hstep := shrink hpos hq' hV (hu _ hpos hle) (hl _ hpos hle) ih.1
    rw [show depth s (k+1) = 3*depth s k/4 by unfold depth; rw [pow_succ]; ring]
    exact ⟨hstep.1,hstep.2.trans ih.2⟩

theorem balance (hD : 0 < D) (hs : 64*D < s) (hq : s ≤ q)
    (h₀D : b₀ < D) (h₁s : b₁ < s/100) (hV : Continuous V)
    (hlim : Tendsto (fun L => charge T V (enlarge L)) atTop (𝓝 0))
    (ho : Flat T V (outside s b₀ b₁))
    (hu : ∀ d, 0 < d → d ≤ s/50 → Flat T V (upper s d))
    (hl : ∀ d, 0 < d → d ≤ s/50 → Flat T V (lower s d)) (n : ℕ) :
    charge T V (enlarge D) + charge T V (χ s q (depth s n)) = 0 :=
  (balance_data hD hs hq h₀D h₁s hV hlim ho hu hl n).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cylinder
end
