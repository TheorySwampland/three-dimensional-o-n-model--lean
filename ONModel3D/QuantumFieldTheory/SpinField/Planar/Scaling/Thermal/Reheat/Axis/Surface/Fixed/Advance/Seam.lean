module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Price.Seam
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Rim.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A common upper bound for any fixed angular clearance follows from
uniform rectangle and shoulder estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Advance.Price

open Equator
open Equator.Quiet Equator.Quiet.Price

open Set MeasureTheory StatisticalMechanics
open Equator.Loop.Probe.Straight.Crown (span charge)

variable {d : ℝ}

theorem slit_bound (hIn : Surface.Drift.Input) (hd : d ∈ Ioc (0:ℝ) (1/8)) :
    ∃ K : ℝ, ∀ τ : Length.Band, ∀ {R r : ℝ} {b : Prop} {A B T : Set ℂ}, Shape R r d b A B T →
      Arm.Slot.charge (Surface.entropy τ) A B T ≤ K := by
  obtain ⟨C,D,hw⟩ := hIn.panels
  obtain ⟨p,L,hp,hL,hl⟩ := Surface.Rim.Series.contact hIn.block hIn.amplitude hw
    (by norm_num : (0:ℝ) < 3/4/32) (by norm_num)
  let e := min (d/1024) (p*d/128)
  have he : 0 < e := by unfold e; have := hd.1; positivity
  obtain ⟨m,hm⟩ := exists_nat_ge (2/e)
  let n := m+1
  have hn : 1 ≤ n := by unfold n; omega
  have hn' : 2 ≤ (n:ℝ)*e := (div_le_iff₀ he).mp
    (hm.trans (Nat.cast_le.mpr (Nat.le_succ m)))
  refine ⟨3 * charge n siteBound C D + 4*(L*p^(3/4/32:ℝ)),?_⟩
  intro τ R r b A B T g
  have hs := Surface.strip τ
  have hb := Surface.partition τ
  let v := e*r
  have hv : 0 < v := mul_pos he g.positive
  have h₁ : 1024*v ≤ d*r := by
    have h : e ≤ d/1024 := min_le_left ..
    simpa only [v,mul_assoc] using mul_le_mul_of_nonneg_right
      (show 1024*e ≤ d by linarith only [h]) g.positive.le
  have h₂ : 128*v ≤ p*(d*r) := by
    have h : e ≤ p*d/128 := min_le_right ..
    simpa only [v,mul_assoc] using mul_le_mul_of_nonneg_right
      (show 128*e ≤ p*d by linarith only [h]) g.positive.le
  have h₃ : 4*r ≤ 2*span n v := by
    unfold span v
    linarith only [mul_le_mul_of_nonneg_right hn' g.positive.le,g.positive]
  have he' : 2*v ≤ d*r := by linarith only [hv,h₁]
  have hs₀ := g.localized (P := A ∪ side B v) hv h₃ (fun _ hz => hz.elim Or.inl fun h => Or.inr h.1.1)
    (g.split (show v ≤ d*r by linarith only [hv,h₁]))
  have hs₁ := g.localized (P := slit B v \ edge B R r v) hv h₃ (fun _ hz => Or.inr hz.1.1) (g.middle he')
  have hs₂ := g.localized (P := edge B R r v) hv h₃ (fun _ hz => Or.inr hz.1.1) (g.boundary he')
  exact (Equator.Quiet.Price.record (D := slit B v) (E := side B v) (X := edge B R r v) hb hs.site hw.nonneg (hw.bound τ) hn g.first g.base g.last (window_endset g.base R r v)
    g.apart g.left g.right (fun _ h => h.1) (fun _ h => h.1) (fun _ h => h.1)
    (fun _ h => h.1) hs₀ hs₁ hs₂).trans (add_le_add le_rfl
      (g.ends hs.submod hb.exterior hs.translate (hl τ) ⟨hp,le_rfl⟩ hL h₁ h₂))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Advance.Price
end
