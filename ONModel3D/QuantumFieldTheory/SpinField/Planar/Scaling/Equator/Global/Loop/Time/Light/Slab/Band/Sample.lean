module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Band.Slide
import Mathlib.Tactic.FinCases

/-! # Analytic samples of the two selected movements in the reflected cube -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Band

open Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (Bit block mem_block)
open Equator.Plane.Bridge (Row Config)
open NonGaussian (betaChi)
open Word (incidentSites)
open scoped Topology Matrix.Norms.L2Operator


namespace Marks

variable {n L R r m p : ℕ} {M : Marks n} {j : Fin 2} {a : Sweep.Site} {a₀ : ℝ}

/-- The normalized cube after the two selections move. -/
def moved (M : Marks n) (L : ℕ) (a : Sweep.Site) (j : Fin 2)
    (u : Chess.Slot → ℤ) (v w : ℤ) : ℂ :=
  Plate.average (markerPeriod L) (markerPeriod L) (markerPeriod L) Finset.univ
    (M.events L a j u v w)

theorem dx_le {v w : ℤ} (hv : |v| ≤ R) (hw : |w| ≤ R) (i : Mark) (k : Fin 2) :
    |dx j v w i k| ≤ (R:ℤ) := by
  rw [dx]
  split_ifs <;> first | exact hv | exact hw | simp

private theorem time_le (M : Marks n) {u : Chess.Slot → ℤ} {v : ℤ}
    (hu : ∀ i, 2*|u i| ≤ (r : ℤ)) (hv : |v| ≤ r) (i : Mark) :
    |(M.events L a j u v 0 i).time -
       (if i.1.2.2 = 0 then 2*(L:ℤ)-1 else 6*(L:ℤ)-1)| ≤ 2*(r:ℤ) := by
  have hh := hu i.1
  rw [events_time, markerTime, dt]
  simp only [ite_self,add_zero]
  simp only [abs_eq_max_neg] at hh hv ⊢
  split_ifs <;> omega

private theorem samples {u : Chess.Slot → ℤ} {v : ℤ} (hp : Facing j L R a M.X.s M.Y.s)
    (hr : 2 ≤ r) (hrR : 32*r ≤ R) (hL : 64*R ≤ L)
    (hc : Plate.Budget n (2*m) (markerPeriod L) (markerPeriod L) (markerPeriod L) a₀ m)
    (hw : Plate.Window (markerPeriod L) L r (2*m))
    (hg : Plate.Gaps (2*m) p (2*m) r r fraction) (hu : ∀ i, 2*|u i| ≤ (r : ℤ))
    (hv : |v| ≤ r) {k : Fin 2} {q : Mark → Bool} (hf : Tilted M L a r k q)
    (hx : ∀ i, dx j v 0 i k = 0) :
    Samples (2*m) (Real.exp m) fraction (fun z : ℤ =>
      Plate.average (markerPeriod L) (markerPeriod L) (markerPeriod L) Finset.univ
        (slide k (M.events L a j u v 0) q (p*z))) := by
  have hR : 2 ≤ R := by omega
  have hvR : |v| ≤ R := by omega
  have hz : |(0 : ℤ)| ≤ R := by simp
  have ht := M.events_cell (j := j) (a := a) (u := u) hL hR hvR hz
    (fun i => (hu i).trans (by omega))
  obtain ⟨hi,hd⟩ := separated (M := M) hp hR hL u (dt j v 0) (dx j v 0) (dx_le hvR hz) ht
  obtain ⟨hi',hd'⟩ := separated_swap (M := M) hp hR hL u (dt j v 0) (dx j v 0) (dx_le hvR hz) ht
  refine hf.samples hc hw hg (by omega) (M.events L a j u v 0) (M.time_le hu hv)
    (M.events_region L a j u v 0) ?_ hi hd hi' hd'
  intro i z
  rw [events_atSite,hx,add_zero]

theorem samples_main {u : Chess.Slot → ℤ} (hp : Facing j L R a M.X.s M.Y.s)
    (hr : 2 ≤ r) (hrR : 32*r ≤ R) (hL : 64*R ≤ L)
    (hc : Plate.Budget n (2*m) (markerPeriod L) (markerPeriod L) (markerPeriod L) a₀ m)
    (hw : Plate.Window (markerPeriod L) L r (2*m))
    (hg : Plate.Gaps (2*m) p (2*m) r r fraction) (hu : ∀ i, 2*|u i| ≤ (r : ℤ)) :
    Samples (2*m) (Real.exp m) fraction (fun z : ℤ => M.moved L a j u (p*z) 0) := by
  have hh := samples (M := M) hp hr hrR hL hc hw hg hu (v := 0) (by simp)
    (main_tilt hp hr hrR hL) (by simp [dx])
  rw [events_zero] at hh
  simpa only [moved,events_main] using hh

theorem samples_cross {u : Chess.Slot → ℤ} (hp : Facing j L R a M.X.s M.Y.s)
    (hr : 2 ≤ r) (hrR : 32*r ≤ R) (hL : 64*R ≤ L)
    (hc : Plate.Budget n (2*m) (markerPeriod L) (markerPeriod L) (markerPeriod L) a₀ m)
    (hw : Plate.Window (markerPeriod L) L r (2*m))
    (hg : Plate.Gaps (2*m) (4*p) (2*m) r r fraction) (hu : ∀ i, 2*|u i| ≤ (r : ℤ))
    {v : ℤ} (hv : |v| ≤ r) :
    Samples (2*m) (Real.exp m) fraction (fun z : ℤ => M.moved L a j u v (4*(p:ℤ)*z)) := by
  have hn : Equiv.swap 0 1 j ≠ j := by fin_cases j <;> decide
  have hh := samples (M := M) hp hr hrR hL hc hw hg hu hv (cross_tilt hp hr hrR hL)
    (by simp [dx,hn])
  simp only [Nat.cast_mul,Nat.cast_ofNat] at hh
  refine Eq.mp (congrArg (Samples (2*m) (Real.exp m) fraction) ?_) hh
  funext z
  dsimp only [moved]
  rw [M.events_cross L a j u v (4*(p:ℤ)*z)]

end Marks

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Band
end
