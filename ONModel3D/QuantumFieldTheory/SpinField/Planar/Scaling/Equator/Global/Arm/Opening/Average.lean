module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Buffer

/-! # From fixed measurements to the average over frames -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening

open Filter MeasureTheory Set
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open Window.Pulse.Tube (Box)
open Slot Buffer

variable {S : Finset Sweep.Site → ℝ} {Λ : ℕ → Finset Sweep.Site}
    {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {r l e a δ η K b C d : ℝ} {z : ℂ} {ω : Circle × ℂ}

namespace Finite

variable {H G Y B T : Finset Sweep.Site}

theorem tendsto (h : Box S Λ R) (X H G : Finset Sweep.Site) :
    Tendsto (fun n => fee (R n ∅) X H G) atTop (𝓝 (fee S X H G)) :=
  ((h.read _).sub (h.read _)).add ((h.read _).sub (h.read _))

/-- Only unmeasured, fixed, finite regions enter the limiting expression.
The two complements in the measured terms can grow along the boxes. -/
theorem limit (h : Box S Λ R)
    (ha : Disjoint (B ∪ T) (H ∪ G)) (hd : Disjoint B T)
    (hy : Disjoint Y (B ∪ T ∪ H ∪ G)) (hp : Disjoint H G)
    (hi : ∀ᶠ n in atTop,
      info (R n) Y B ((Λ n \ Y) \ ((B ∪ T) ∪ G)) ≤ δ ∧
      info (R n) Y T ((Λ n \ Y) \ ((B ∪ T) ∪ H)) ≤ δ) :
    fee S (B ∪ T) (H ∪ Y) G ≤ fee S Y (B ∪ T ∪ H) G + (δ + δ) := by
  apply le_of_tendsto_of_tendsto (tendsto h _ _ _) ((tendsto h _ _ _).add_const _)
  filter_upwards [h.finite,h.grow.eventually_ge_atTop (B ∪ T ∪ H ∪ G ∪ Y),hi]
    with n hn hu hi'
  have hy' : Y ⊆ Λ n := Finset.subset_union_right.trans hu
  have hh : H ⊆ Λ n \ Y := by grind [Finset.disjoint_left]
  have hg : G ⊆ Λ n \ Y := by grind [Finset.disjoint_left]
  have hx : B ∪ T ⊆ Λ n \ Y := by grind [Finset.disjoint_left]
  exact (compare hn hy' hh hg hx ha hp).trans (add_le_add le_rfl
    ((separate hn hy' hh hg hx ha hd).trans (add_le_add hi'.1 hi'.2)))

end Finite

variable {X H G Y : Set ℂ}

def reading (S : Finset Sweep.Site → ℝ) (X H G : Set ℂ) (ω : Circle × ℂ) :=
  Finite.fee S (sites ω X) (sites ω H) (sites ω G)

theorem mean (S : Finset Sweep.Site → ℝ)
    (hx : Sweep.Window X) (hh : Sweep.Window H) (hg : Sweep.Window G) :
    Integrable (reading S X H G) law ∧ (∫ ω, reading S X H G ω ∂law) = price S X H G := by
  have h₁ := integrable_sites S (hx.union hh)
  have h₂ := integrable_sites S hh
  have h₃ := integrable_sites S (hx.union hg)
  have h₄ := integrable_sites S hg
  have he (ω : Circle × ℂ) : reading S X H G ω =
      S (sites ω (X ∪ H)) - S (sites ω H) + (S (sites ω (X ∪ G)) - S (sites ω G)) := by
    rw [sites_union hx.bounded hh.bounded,sites_union hx.bounded hg.bounded]
    rfl
  simp only [funext he]
  exact ⟨(h₁.sub h₂).add (h₃.sub h₄),by
    have ha := integral_add (h₁.sub h₂) (h₃.sub h₄)
    simp only [Pi.sub_apply,integral_sub h₁ h₂,integral_sub h₃ h₄] at ha
    exact ha⟩

theorem average_le (hx : Sweep.Window X) (hh : Sweep.Window H)
    (hy : Sweep.Window Y) (hg : Sweep.Window G)
    (hw : ∀ᵐ ω ∂law, reading S X (H ∪ Y) G ω ≤ reading S Y (X ∪ H) G ω + δ) :
    price S X (H ∪ Y) G ≤ price S Y (X ∪ H) G + δ := by
  obtain ⟨hi,he⟩ := mean S hx (hh.union hy) hg
  obtain ⟨hj,hf⟩ := mean S hy (hx.union hh) hg
  rw [← he,← hf]
  refine (integral_mono_ae hi (hj.add (integrable_const δ)) hw).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add hj (integrable_const δ)]
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening
end
