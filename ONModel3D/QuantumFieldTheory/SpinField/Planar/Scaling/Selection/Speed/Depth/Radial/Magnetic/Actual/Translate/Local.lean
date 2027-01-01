module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate.Size
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate.Physical
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! First lower the outer panel, then move the origin and
finally lower the panel again about the parent site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate

open Finset Reference UniqueCFT.Report Filter MeasureTheory NonGaussian
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Chain.Scale.Report.Gain.Carrier (Decays)
open Chain.Scale.Report.Gain.Carrier.Balance
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open StatisticalMechanics (mem_move)
open Actual.Update (Layers posterior)
open Actual.Update.Ring (input input_two input_le span span_pos moment_iff Step start)
open Actual.Update.Dual (reading reading_apply Priced)
open Reverse (normAt normAt_nonneg normAt_mono lift mass)
open Meet.Taylor (table)
open Real (exp)
open scoped Classical

local notation "τ" => StatisticalMechanics.move
local notation "Ω" => SpinConfiguration 2

variable {A : Type} {m N n s l r a d k M : ℕ} {u v : Site}
    {H : Layers A} {δ D c C ρ B : ℝ} {ν : ProbabilityMeasure Ω}

variable {η : ℝ}

set_option maxHeartbeats 1200000 in
theorem localize (hν : IsFreeBoundaryState betaChi ν) (hr : Update.Ring.Physical ν η)
    (m d k a : ℕ) (hm : 0 < m) (hk : 0 < k) (hd : 0 < δ) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∃ R : ℕ,
    ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {q z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
      (hq : ∀ S x, 0 < entries q S x) (_hz : ∀ S x, 0 < entries z S x)
      {N : ℕ} {F : Reverse.Row A N} {B : ℝ} {H : Layers A},
      Step ν hc q z η → Step ν hc q z (display hν).choose → Homogeneous z →
      0 ≤ B → Priced z k a B F → Decays q (input d k) δ 1 H →
      ∀ {n M l : ℕ} {u : Site}, R ≤ M → Margin d n M → u ∈ box l →
      let s := size m d l M
      2*s ≤ N → ∀ (hn : n ≤ M) (hv : τ (width m • u) (box n) ⊆ box N)
        (hu : τ u (box M) ⊆ box N) (f : Reverse.Test A n),
        Moment (table q hq (box n)) (input d k) 1 f →
        |reading hc hq d H F (place hv f) -
          F (place hu (posterior hc hq M d H (lift hn f)))| ≤
          B*(1+((2*s:ℕ):ℝ))^a*(C*exp (-(c*M))) := by
  obtain ⟨ρ,hρ,hl⟩ := physical hν m d k hk hd 1
  obtain ⟨R,hR⟩ := eventually_atTop.1 hl
  obtain ⟨c₀,hc₀,_,_,R₀,h₀⟩ := Update.Dual.result hr m d k a hk hd one_pos
  obtain ⟨c₁,hc₁,C,hC,R₁,h₁⟩ := tail hν hr m d k 0 hm hk hd
  have hm₀ := Reverse.mass_nonneg a c₀
  refine ⟨min ρ (min c₀ c₁),lt_min hρ (lt_min hc₀ hc₁),2^a*mass a c₀+1+C,
    by positivity,max R (max R₀ R₁),?_⟩
  intro A _ _ _ _ q z K hc hq hz N F B H ht ht' hh hB hp hH n M l u hM hi hx s hs hn hv hu f hf
  obtain ⟨hMs,hls,h₄,hspan,hsize,hspan'⟩ := geometry m d l hn
  have hNs : 2*s ≤ N := hs
  have hₙ : combine l m+n ≤ 2*s := by omega
  have hₗ := move_inside hx hls
  have hm' := range_move m n hx
  have hF := placed hz hh hk hₗ hs hp
  have hg := (h₀ hc hq hz ht hH hp hB).2 (2*s) (by omega) hs (combine l m+n)
    (by omega) hₙ (place hm' f)
  rw [norm_place hq ht.homogeneous (Update.Ring.input_pos d hk),lift_place] at hg
  have h₁' := h₁ hc hq hz ht ht' (by positivity) hF hH (by omega) hi hn hMs f hf
  rw [pow_zero,mul_one] at h₁'
  have he := hR s (by omega) hc hq hz ht' hH hₗ hx h₄ hspan' (hn.trans hMs)
    (hm'.trans (box_subset hₙ)) hf
  let Y := posterior hc hq (2*s) d H (lift hₙ (place hm' f))
  let Z := place hₗ (posterior hc hq s d H (lift (hn.trans hMs) f))
  have hu' : normAt z k (Y-Z) ≤ exp (-(ρ*s)) := (moment_iff hz hk _).mp he
  have hy := (hp (2*s) hs (Y-Z)).trans (mul_le_mul_of_nonneg_left hu' (by positivity))
  rw [map_sub,map_sub] at hy
  exact roll hB (by positivity) hC.le hρ hc₀ hc₁ hMs
    (hg.trans (mul_le_of_le_one_right (by positivity)
      ((moment_iff hq (Update.Ring.input_pos d hk) f).mp hf))) hy h₁'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate
end
