module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Fixed.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Fixed.Belt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! For a fixed outer truncation the sensor estimate is uniform in
the threshold of the chord gate, even at the finer lattice width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Fixed

open Real Set Metric
open Motion
open Final.Raw (Tile Patch)
open QFTInfra.Foundation (Point)

variable {t s u h K A B : ℝ} {x y : Point 2}

open Critical NonGaussian Stress.Fixed MeasureTheory Filter
open Source.Lattice (Window)
open Equator.Quiet.Profile.Insertion (Frame cut cut_one cut_mem cut_smooth cut_compact cut_zero)
open scoped Topology

variable {F : Frame} {w : Window} {n ε b C : ℝ}
open Final.Raw (reading)
variable {D U R E a : ℝ}

theorem probe_cost (H : WindowBound n) (a : Side K A)
    (hm : amplitude n K A U) (hk : 1 ≤ K) (hU : 0 < U) :
    ∃ C > (0:ℝ), ∀ {F : Frame} {w : Window} {t s ε h b E : ℝ},
      Ready F w → Circle K s n → t ∈ Icc (0:ℝ) 1 → 0 < ε →
      h ∈ Ioc (0:ℝ) (min A (1/100)) → h ≤ H.δ → b ∈ Ioc (0:ℝ) h →
      0 ≤ E → Prices F w K A E →
      |Lattice.probe F w t s ε n b - Lattice.probe F w t s ε n h| ≤
        C * h^(7/8:ℝ) * E := by
  obtain ⟨D,hD,hd⟩ := belt
  obtain ⟨V,hV,hv⟩ := patch_estimate
  have h₀ := zero_lt_one.trans_le hk
  have h₁ := zero_lt_one.trans_le hD
  have h₂ := cost_pos hk a.positive hV hU
  refine ⟨D*K^3*cost K A V U,by positivity,?_⟩

  intro F w t s ε h b E e hc ht hε hh ht' hb he hp
  have hs := (inv_pos.mpr h₀).trans_le hc.curve.1
  have hh' := hh.1
  refine e.probe _ hs H ⟨hb.1,hb.2.trans ht'⟩ ⟨hh.1,ht'⟩ _ _ (by positivity) ?_
  intro u hu
  have h₃ := spatial e H a hm hc ht hu hε hh ht'
  have h₄ := spatial e H a hm hc ht hu hε ⟨hb.1,hb.2.trans hh.2⟩ (hb.2.trans ht')
  rw [← integral_sub (integrable hc h₄) (integrable hc h₃)]
  have he' : 0 ≤ cost K A V U*h^(7/8:ℝ)*E := by positivity
  refine (hd A K _ hk a.positive (a.small hk) he' _ (h₄.sub h₃) ?_
    (hv e H a hm hc ht hu hε hh ht' hb he hp)).trans_eq (by ring)
  intro x hx
  by_cases hy : value F w t s ε n b u x = 0
  · exact hc.active (show value F w t s ε n h u x ≠ 0 from
      fun hy' => hx (by simp only [Pi.sub_apply,hy,hy',sub_zero]))
  exact hc.active hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Fixed
end
