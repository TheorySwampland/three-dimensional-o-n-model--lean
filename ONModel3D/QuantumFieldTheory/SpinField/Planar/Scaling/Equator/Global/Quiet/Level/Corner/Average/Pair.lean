module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Average.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pass the regional four-term inequality to variations. Its consequence
is stable under uniform limits of base profiles and under addition of
a profile with a constant limiting response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Average

open Filter MeasureTheory Set
open scoped Topology

variable {a b c d s t h B C K L ε α β : ℝ} {η F G U V P : ℝ → ℝ}

variable {ρ : ℝ → C(Circle, ℝ) → ℝ} {f g u v : C(Circle, ℝ)}

/-- Supermodularity of the limiting response at u in directions f and g. -/
def Super (ρ : ℝ → C(Circle, ℝ) → ℝ) (η : ℝ → ℝ) (u f g : C(Circle, ℝ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝[>] (0:ℝ),
    variation ρ η h (u+f) + variation ρ η h (u+g) ≤
      variation ρ η h (u+f+g) + variation ρ η h u + ε

theorem choose_error (C : ℝ) (hε : 0 < ε) : ∃ d : ℝ, 0 < d ∧ d * C ≤ ε := by
  have ht : Tendsto (fun d : ℝ => d*C) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hi.mul_const C
  obtain ⟨d,hd,he⟩ := ((show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin).and
    (ht.eventually_lt_const hε)).exists
  exact ⟨d,hd,he.le⟩

theorem OrderedLayer.super (l : OrderedLayer ρ B) (w : Window η a b K)
    (hL : 0 ≤ L) (hs : ∀ e : ℝ, 0 < e → ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ P, Rising P e ∧
      ∀ d ∈ Ioo 0 h, ∀ r ∈ Ioo a b,
        ρ r (h • (u+f)) + ρ r (h • (u+g)) ≤
          ρ (r+d) (h • (u+f+g)) + ρ (r+d) (h • u) + e*h +
            (P (r+L*h) - P (r-L*h))) : Super ρ η u f g := by
  intro ε hε
  obtain ⟨e,he,hb⟩ := choose_error ((∫ r, η r) + 2*K*L) hε
  filter_upwards [self_mem_nhdsWithin,hs e he] with h hh h₀
  have hp : 0 < h := hh
  obtain ⟨P,hP,hi⟩ := h₀
  have ha := w.four (l.rising (h • (u+f))).mono (l.rising (h • (u+g))).mono
    (l.rising (h • (u+f+g))) (l.rising (h • u)) hP hL hp hi
  rw [l.variation_eq w,l.variation_eq w,l.variation_eq w,l.variation_eq w,
    ← mul_add,← mul_add,inv_mul_le_iff₀ hp,mul_add,mul_inv_cancel_left₀ hp.ne']
  linarith only [ha,mul_le_mul_of_nonneg_left hb hp.le]

theorem Super.close (l : OrderedLayer ρ B) (w : Window η a b K)
    (hs : ∀ d : ℝ, 0 < d → ∃ v : C(Circle, ℝ), (∀ z, |u z-v z| ≤ d) ∧ Super ρ η v f g) :
    Super ρ η u f g := by
  intro ε hε
  obtain ⟨d,hd,hb⟩ := choose_error (4*K*B) (half_pos hε)
  obtain ⟨v,hv,ht⟩ := hs d hd
  filter_upwards [self_mem_nhdsWithin,ht _ (half_pos hε)] with h hh h₁
  have hl (p : C(Circle, ℝ)) :
      variation ρ η h (u+p) ≤ variation ρ η h (v+p) + K*B*d := by
    refine l.compare w hh hd.le fun z => ?_
    simp only [ContinuousMap.add_apply]
    linarith only [(abs_le.mp (hv z)).2]
  have hr (p : C(Circle, ℝ)) :
      variation ρ η h (v+p) ≤ variation ρ η h (u+p) + K*B*d := by
    refine l.compare w hh hd.le fun z => ?_
    simp only [ContinuousMap.add_apply]
    linarith only [(abs_le.mp (hv z)).1]
  have h₂ := hr (f+g)
  have h₃ := hr 0
  rw [← add_assoc,← add_assoc] at h₂
  rw [add_zero,add_zero] at h₃
  linarith only [hb,h₁,h₂,h₃,hl f,hl g]

theorem Super.translate (hs : Super ρ η u f g)
    (ht : ∀ p, Tendsto (fun h => variation ρ η h (p+v) - variation ρ η h p)
      (𝓝[>] (0:ℝ)) (𝓝 c)) :
    Super ρ η (u+v) f g := by
  intro ε hε
  have he := ((ht (u+f)).add (ht (u+g))).sub ((ht (u+f+g)).add (ht u))
  rw [sub_self] at he
  filter_upwards [hs _ (half_pos hε),he.eventually_lt_const (half_pos hε)] with h hi hj
  rw [add_right_comm u v f,add_right_comm u v g,add_right_comm (u+f) v g]
  linarith only [hi,hj]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Average
