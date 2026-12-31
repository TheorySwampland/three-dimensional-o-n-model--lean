module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Bridge.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The same constants work at every small radius. At each
radius choose the better of the half-plane comparison and
the strong slit. Their auxiliary exterior algebras may differ. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Bridge

open Set Real Filter Biarc Wing Wing.Collar
open Strong.Hinge (Priced)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {F : ℝ → ℝ} {X : H} {M : Set ℂ → VonNeumannAlgebra H}
    {Δ a b C D L η w R T l l₀ t δ ε d : ℝ}

local notation "𝓜" => planeNet G.net

theorem Interior.mono (h : Interior X M R a) (hab : a ≤ b) : Interior X M R b := by
  intro e he
  obtain ⟨f,p,q,c,hf,hg,hp,hq⟩ := h e he
  exact ⟨f,p,q,c,hf,hg,hp,hq.trans (ENNReal.ofReal_le_ofReal hab)⟩

theorem both [TopologicalSpace.SeparableSpace H] (s : Setting G ξ T C)
    (hp : Priced (ξ T) 𝓜 l₀ δ C) (hs : Size l₀ δ t w) (hl : l ∈ Ioc (0:ℝ) w)
    (hw : Width l d δ) (hε : ε ∈ Icc (0:ℝ) l) (he : Strong.Estimates (ξ T) 𝓜 48 d ε)
    (hb : Boost.Priced (ξ T) 𝓜 L η D) (hd : 0 ≤ D) (g : Range w L η R) :
    Interior (ξ T) 𝓜 R (10^95*(C+D+1)*min (Wing.weight (short R)) (Wing.weight l)) := by
  have hR := g.small.1
  have hu : short R ≤ w := by linarith only [g.cutoff.2,g.room,hR]
  have hv := hs.shrink ⟨g.cutoff.1,hu⟩
  have hc := s.pos
  by_cases hi : short R ≤ l
  · rw [min_eq_left (weight_mono g.cutoff.1 hi (hs.shrink hl).unit.2)]
    refine (shallow s hp hv hb hd ⟨hR,by linarith only [g.small.2]⟩
      ⟨g.cutoff.1,by linarith only [g.cutoff.2,hR]⟩ g.narrow g.boost g.height g.price).mono ?_
    unfold allowance
    linarith only [mul_nonneg hd (weight_pos hv.unit).le]
  rw [min_eq_right (weight_mono hl.1 (le_of_not_ge hi) hv.unit.2)]
  refine (deep s hp (hs.shrink hl) hw hε he g.small ((le_of_not_ge hi).trans g.cutoff.2)).mono ?_
  unfold allowance
  linarith only [mul_nonneg hd (weight_pos (hs.shrink hl).unit).le]

def Uniform (G : Ground H) (ξ : ℝ → H) (_ : ℝ → ℝ) (Δ : ℝ) :=
  ∃ u C : ℝ, 0 < u ∧ 0 < C ∧
    ∀ σ ∈ Ioo (3/4:ℝ) 1, ∀ᶠ T : ℝ in atTop,
      let m := T^(1/(3-Δ))
      ∀ R ∈ Ioc (0:ℝ) u, Interior (ξ T) (planeNet G.net) R
        (C*(m*m^(-σ))^36*min (Wing.weight (short R)) (Wing.weight (m^(-1/4:ℝ))))

theorem uniform [TopologicalSpace.SeparableSpace H]
    (h : Ready G ξ F Δ) (hn : Strong.Narrow G ξ F Δ) (hΔ : Δ < 3)
    (hb : Boost.Estimate G ξ F Δ) : Uniform G ξ F Δ := by
  obtain ⟨_,t,w,l₀,δ,C,_,_,hs,hC,he⟩ := h
  obtain ⟨L,η,D,hL,hη,hD,hb⟩ := hb
  obtain ⟨u,hu,hg⟩ := choose_range hs.small.1 hL hη
  refine ⟨u,10^95*(C+D+1),hu,by positivity,fun σ hσ => ?_⟩
  obtain ⟨k,hk⟩ := collar_power hσ.2
  have hσ' : σ ∈ Ioo (0:ℝ) 1 := ⟨by linarith only [hσ.1],hσ.2⟩
  have hm := tendsto_rpow_atTop (show 0 < 1/(3-Δ) from one_div_pos.mpr (sub_pos.mpr hΔ))
  have hl := (tendsto_rpow_neg_atTop (show 0 < (1:ℝ)/4 by norm_num)).comp hm
  have hd := hs.small.1.trans_le hs.reserve
  filter_upwards [he σ hσ',hn 48 σ (by norm_num) hσ' k,hb σ hσ',
    hm.eventually (eventually_ge_atTop 1),hl.eventually_lt_const hs.small.1,
    hl.eventually_lt_const (show 0 < δ/10^20 by positivity)] with T hT hN hB hM hW hδ
  intro m R hR
  have hM' : 1 ≤ m := hM
  have hp := zero_lt_one.trans_le hM'
  have hW' : m^(-1/4:ℝ) < w := by rw [neg_div]; exact hW
  have hδ' : m^(-1/4:ℝ) < δ/10^20 := by rw [neg_div]; exact hδ
  have hh := scale_window hM' hσ (by linarith only [hW',hs.small.2]) hδ'.le
  have h₁ : m^(-σ) ≤ 1 := by simpa using
    rpow_le_rpow_of_exponent_le hM' (neg_nonpos.mpr hσ'.1.le)
  have h₂ : 1 ≤ m*m^(-σ) := by
    have hi := one_le_rpow hM' (sub_nonneg.mpr hσ.2.le)
    rwa [sub_eq_add_neg,rpow_add hp,rpow_one] at hi
  have hε : 1/(m*m^(-σ))^k ∈ Icc (0:ℝ) (m^(-1/4:ℝ)) := ⟨by positivity,hk m hM'⟩
  have h₃ : 0 ≤ D*(m*m^(-σ))^36 := by positivity
  obtain ⟨s,hs'⟩ := hT
  refine (both s hs' hs ⟨hh.unit.1,hW'.le⟩ hh hε (hN _ le_rfl h₁) hB h₃ (hg R hR)).mono ?_
  have hr := hg R hR
  have hi : short R ≤ w := by linarith only [hr.cutoff.2,hr.room,hr.small.1]
  have hj := le_min (weight_pos (hs.shrink ⟨hr.cutoff.1,hi⟩).unit).le
    (weight_pos (hs.shrink ⟨hh.unit.1,hW'.le⟩).unit).le
  apply mul_le_mul_of_nonneg_right _ hj
  linarith only [one_le_pow₀ h₂ (n := 36)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Bridge
end
