module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Bridge.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Bridge.Deep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Pay for the short change of background and then use one
separated-band estimate. The resulting bound includes the
entire terminal series and is uniform at a fixed source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Bridge

open Set Real Biarc Wing
open Strong.Hinge (Priced)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {f : Frame} {R l a b C D L η l₀ δ t T u : ℝ}

local notation "𝓜" => planeNet G.net

theorem slit_price (h : Strip f R l) (hh : R^5 ≤ l^4) (hc : 0 ≤ D) :
    Boost.cost D (4*R+4*R) (l/10^18) (100*R^2) ≤ 10^61*D*Wing.weight l := by
  have hr := h.size.1
  have hl := h.width.1
  have he : l ≤ R := by linarith only [h.width.2,hr]
  have hu : l ≤ 1 := by linarith only [he,h.size.2]
  have hf : (1+(4*R+4*R)/(l/10^18))*((100*R^2)/(l/10^18))^2 ≤ 10^60*l := by
    field_simp
    linarith only [hh,mul_le_mul_of_nonneg_right he (pow_nonneg hr.le 4),pow_pos hl 4]
  have hg : log (exp 1*(l/10^18)/(100*R^2)^2) ≤ 4*(1-log l) := by
    have hi : exp 1*(l/10^18)/(100*R^2)^2 ≤ exp 1/l^4 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      linarith only [pow_le_pow_left₀ hl.le he 4,mul_le_mul_of_nonneg_right hu (pow_nonneg hl.le 4),
        pow_nonneg hr.le 4]
    refine (log_le_log (by positivity) hi).trans ?_
    rw [log_div (exp_pos _).ne' (by positivity),log_exp,log_pow]
    norm_num
    linarith only
  have hn : 0 ≤ 1-log l := by linarith only [log_nonpos hl.le hu]
  unfold Boost.cost
  rw [weight_formula hl,mul_assoc D]
  refine (mul_le_mul_of_nonneg_left hg (by positivity)).trans ?_
  have hi := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf hc) hn
  linarith only [hi,mul_nonneg (mul_nonneg hc hl.le) hn]

theorem strip_charge [TopologicalSpace.SeparableSpace H] (s : Setting G ξ T C)
    (h : Strip f R l) (hp : (a,b) ∈ sample) (hs : Size l₀ δ t l)
    (hb : Boost.Priced (ξ T) 𝓜 L η D) (hd : 0 ≤ D)
    (hi : 10*R ≤ L) (hj : 10^20*R^2 ≤ η*l) (hk : R^5 ≤ l^4)
    (ha : Amount (ξ T) 𝓜 t (l/100) C a u) :
    chargeAt (ξ T) (𝓜 (region f R a 0 a)) (𝓜 (advance f R a b 0 l)) (𝓜 (probe f R)) ≤
      ENNReal.ofReal (9*u) + ENNReal.ofReal (10^61*D*Wing.weight l) := by
  obtain ⟨_,_,⟨q⟩⟩ := s.source
  have m : Seamless 𝓜 := ⟨q.planar,q.circles⟩
  have hv : a ∈ Icc (-5:ℝ) (-4) := hp.1
  have hw : b ∈ Icc (-1:ℝ) (-(1/2)) := hp.2
  have hr := h.size.1
  have hl := h.width.1
  have hs' := hs.shrink (show l/100 ∈ Ioc (0:ℝ) l from ⟨by positivity,by linarith only [hl]⟩)
  have hg : Pivot.Tent.Data f 10 a (-l/3) (l/100) := by
    refine ⟨hs'.small,?_,by norm_num,(sample_inside hp).1.trans (by norm_num),
      by linarith only [hv.2],by norm_num,ha.nonzero,?_,?_⟩
    · exact abs_le.mpr (by constructor <;> linarith only [hl])
    · rw [h.point,sub_self,norm_zero]; norm_num
    rw [h.normal,sub_self,norm_zero]; norm_num
  refine (insert_strip s hg hs'.anchor ha (region_open _ _ _ _ _) (hinge_open _ _ _)
    (region_rim m s.rotations _ _ _ _ _) subset_union_left
    (h.after_disjoint (by linarith only [hv.2,hw.1] : a ≤ b))
    ((probe_disjoint _ _).mono_right (fun _ hz => (h.window_inside hz).2))
    (h.window_arc (by linarith only [hv.1])) (fun _ => h.hinge_tube hv)).trans
      (add_le_add le_rfl ?_)
  change chargeAt (ξ T) (𝓜 (before f R a l)) (𝓜 (after f R a b l)) (𝓜 (probe f R)) ≤ _
  rw [quarter_charge m s.rotations s.vacuum (before_open _ _ _ _)
    (after_open _ _ _ _ _) (probe_open _ _)]
  obtain ⟨h₁,h₂,h₃⟩ := h.slit_bounds
  exact (hb _ _ _ _ _ _ h₁ h₂ (by positivity) (by positivity) (by positivity)
    (by linarith only [hi,h.width.2,hr]) ⟨by positivity,by linarith only [hj]⟩
    h₃ _ _ _ (h.changes hp)).trans (ENNReal.ofReal_le_ofReal (slit_price h hk hd))

theorem shallow [TopologicalSpace.SeparableSpace H] (s : Setting G ξ T C)
    (hp : Priced (ξ T) 𝓜 l₀ δ C) (hs : Size l₀ δ t l)
    (hb : Boost.Priced (ξ T) 𝓜 L η D) (hd : 0 ≤ D)
    (hR : R ∈ Ioc (0:ℝ) (1/10^80)) (hl : l ∈ Ioc (0:ℝ) (R/4)) (hg : 10^15*R^2 ≤ l)
    (hi : 10*R ≤ L) (hj : 10^20*R^2 ≤ η*l) (hk : R^5 ≤ l^4) :
    Interior (ξ T) 𝓜 R (allowance C l+10^61*D*Wing.weight l) := by
  obtain ⟨⟨a,b⟩,hab,v,u,hv,ha,hu⟩ := draw_strip hs s.pos hp
  intro e he
  let f := Frame.origin e he
  have h : Strip f R l := ⟨rfl,rfl,hR,hl,hg⟩
  refine ⟨f,a,b,0,rfl,by change -(3/4:ℝ) ≤ 1; norm_num,hab,?_⟩
  have hf : ‖f.base-north‖ ≤ 1/10^40 := by rw [h.point,sub_self,norm_zero]; norm_num
  have hn : ‖f.normal-triple 0 1 0‖ ≤ 1/100 := by rw [h.normal,sub_self,norm_zero]; norm_num
  refine (gain_bound s hab hR hl hf hn 0 hv).trans
    ((add_le_add (strip_charge s h hab hs hb hd hi hj hk ha) le_rfl).trans ?_)
  have hc := allowance_pos s.pos hs.unit
  have hw := weight_pos hs.unit
  rw [add_right_comm,ENNReal.ofReal_add hc.le (by positivity)]
  exact add_le_add hu le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Bridge
end
