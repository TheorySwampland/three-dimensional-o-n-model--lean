module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Price.Peel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A fixed angular clearance gives a uniform price across the
annular section, including all radii below the lattice scale. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Price

open Set MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Plane (entropy)
open Loop.Probe.Straight.Crown (span charge)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {d : ℝ}

theorem slit_bound (hν : IsFreeBoundaryState betaChi ν) (hd : d ∈ Ioc (0:ℝ) (1/8)) :
    ∃ K : ℝ, ∀ {R r : ℝ} {b : Prop} {A B T : Set ℂ}, Shape R r d b A B T →
      Arm.Slot.charge (entropy ν) A B T ≤ K := by
  obtain ⟨C,D,hC,_,hr⟩ := Prior.rectangle
  have hs := Plane.strip hν
  have hb := Plane.box hν
  obtain ⟨p,L,hp,hL,hl⟩ := Contact.local_of
    (Shoulder.bound hν (by norm_num : (0:ℝ) < 3/4) (by norm_num))
  let e := min (d/1024) (p*d/128)
  have he : 0 < e := by unfold e; have := hd.1; positivity
  obtain ⟨m,hm⟩ := exists_nat_ge (2/e)
  let n := m+1
  have hn : 1 ≤ n := by unfold n; omega
  have hn' : 2 ≤ (n:ℝ)*e := (div_le_iff₀ he).mp
    (hm.trans (Nat.cast_le.mpr (Nat.le_succ m)))
  refine ⟨3 * charge n (entropy ν {0}) C D + 4*(L*p^(3/4/32:ℝ)),?_⟩
  intro R r b A B T g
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
  exact (record (D := slit B v) (E := side B v) (X := edge B R r v) hb hs.site hC hr hn g.first g.base g.last (window_endset g.base R r v)
    g.apart g.left g.right (fun _ h => h.1) (fun _ h => h.1) (fun _ h => h.1)
    (fun _ h => h.1) hs₀ hs₁ hs₂).trans (add_le_add le_rfl
      (g.ends hs.submod hb.exterior hs.translate hl ⟨hp,le_rfl⟩ hL h₁ h₂))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Price
