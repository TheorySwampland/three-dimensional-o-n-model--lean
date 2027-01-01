module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Step.Endpoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Use the optical readings only for positive curvatures.
The zero extension makes a measurable representative on the
real line, with exactly the original values on every band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Peak Peak.Curvature Peak.Exchange
open Source.Lattice (Window)
open Equator.Quiet.Profile.Insertion (Frame)
open Seam (Priced)
open scoped Topology

namespace Fixed

variable {f g : ℝ → ℝ} {C D x y a : ℝ}

def extend (f : ℝ → ℝ) : ℝ → ℝ := (Ioi (0:ℝ)).piecewise f (fun _ => 0)

theorem positive (f : ℝ → ℝ) (ha : 0 < a) : extend f a = f a :=
  by simp [extend,ha]

theorem measurable (h : ContinuousOn f (Ioi 0)) : Measurable (extend f) :=
  h.measurable_piecewise continuousOn_const measurableSet_Ioi

theorem continuous_band (h : ContinuousOn f (Ioi 0)) (x : ℝ) :
    ContinuousOn (extend f) (Peak.Exchange.band x) :=
  (h.mono (show Peak.Exchange.band x ⊆ Ioi 0 from fun _ hu => (exp_pos _).trans_le hu.1)).congr fun _ hu =>
    positive f ((exp_pos _).trans_le hu.1)

theorem add (hf : Priced (C*a) x f) (hg : Priced (D*a) x g) :
    Priced ((C+D)*a) x (fun s => f s+g s) := by
  obtain ⟨u,v,hu,hv,hs,hl⟩ := hf
  obtain ⟨w,z,hw,hz,hr,ht⟩ := hg
  rw [add_mul]
  refine ⟨u+w,v+z,(abs_add_le ..).trans (add_le_add hu hw),
    (abs_add_le ..).trans (add_le_add hv hz),fun s h => ?_,fun s h => ?_⟩
  · rw [show f s+g s-(u+w+(v+z)*s) = (f s-(u+v*s))+(g s-(w+z*s)) by ring,add_mul]
    exact (abs_add_le ..).trans (add_le_add (hs s h) (hr s h))
  · rw [add_mul]
    exact (abs_add_le ..).trans (add_le_add (hl s h) (ht s h))

theorem control (h : Priced C x f) (hc : C ≤ D) (he : 2 ≤ exp x)
    (hf : ContinuousOn f (Ioi 0)) : Controlled D x (extend f) := by
  obtain ⟨u,v,hu,hv,hs,hl⟩ := h
  refine ⟨u,v,measurable hf,he,hu.trans hc,hv.trans hc,fun s h => ?_,fun s h => ?_⟩
  · have hp := (exp_pos _).trans_le h.1
    rw [positive f hp]
    exact (hs s h).trans (mul_le_mul_of_nonneg_right hc (rpow_pos_of_pos hp _).le)
  · have hp := zero_lt_one.trans_le h.1
    rw [positive f hp]
    exact (hl s h).trans (mul_le_mul_of_nonneg_right hc hp.le)

theorem value (h : Priced C x f) (ha : a ∈ Peak.Exchange.band x) :
    |extend f a| ≤ C*(a^(7/4:ℝ)+1+a) := by
  obtain ⟨u,v,hu,hv,hs,hl⟩ := h
  have hp := (exp_pos _).trans_le ha.1
  rw [positive f hp]
  rcases le_total a 1 with he|he
  · have hb := (abs_add_le u (v*a)).trans
      (add_le_add hu (show |v*a| ≤ C*a by
        rw [abs_mul,abs_of_pos hp]
        exact mul_le_mul_of_nonneg_right hv hp.le))
    have hi := (abs_add_le (f a-(u+v*a)) (u+v*a)).trans
      (add_le_add (hs _ ⟨ha.1,he⟩) hb)
    rw [sub_add_cancel] at hi
    exact hi.trans_eq (by ring)
  exact (hl _ ⟨he,ha.2⟩).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (by positivity)) ((abs_nonneg _).trans hu))

end Fixed

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
