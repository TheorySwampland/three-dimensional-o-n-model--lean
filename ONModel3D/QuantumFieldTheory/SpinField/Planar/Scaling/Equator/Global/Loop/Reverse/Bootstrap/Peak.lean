module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Bootstrap.Trial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Removing the historical arm price

At any fixed radius the largest arm price is finite by the site bound.
Hence the small coefficient is absorbed on each finite interval. No
growth bound at large radius is needed for this step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse.Bootstrap

open MeasureTheory Set Filter Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot.Step Arm.Slot.Step.Jump

variable {S : Finset Sweep.Site → ℝ} {C M R r : ℝ} {v w : ℝ → ℝ}

def peak (S : Finset Sweep.Site → ℝ) (r : ℝ) :=
  sSup ((fun u => excess S u (8*u)) '' Ioc 0 r)

theorem le_peak (hs : StripEntropy S M) (hr : 0 < r) (hR : r ≤ R) :
    excess S r (8*r) ≤ peak S R := by
  have hb : BddAbove ((fun u => excess S u (8*u)) '' Ioc 0 R) := by
    refine ⟨16*M*R^2,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact Arm.Envelope.initial hs R u hu
  exact le_csSup hb (mem_image_of_mem _ ⟨hr,hR⟩)

theorem peak_nonneg (hs : StripEntropy S M) (hr : 0 < r) :
    0 ≤ peak S r :=
  (excess_nonneg hs.submod hs.translate hs.nonneg r
    (show 0 ≤ 8*r by positivity)).trans (le_peak hs hr le_rfl)

theorem peak_le (hr : 0 < r) (h : Arm.Envelope.Within S r C) :
    peak S r ≤ C := by
  apply csSup_le (show ((fun u => excess S u (8*u)) '' Ioc 0 r).Nonempty from
    ⟨_,mem_image_of_mem _ ⟨hr,le_rfl⟩⟩)
  rintro _ ⟨u,hu,rfl⟩
  exact h u hu

theorem peak_mono (hs : StripEntropy S M) : MonotoneOn (peak S) (Ioi 0) := by
  intro x hx y _ hy
  exact peak_le hx fun _ hu => le_peak hs hu.1 (hu.2.trans hy)

theorem Absorbed.control (h : Absorbed S v) (hm : MonotoneOn v (Ioi 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ K ≥ (0:ℝ), ∀ r > (0:ℝ), peak S r ≤ K + δ*v r := by
  obtain ⟨K,hK,hK'⟩ := h δ hδ
  refine ⟨K,hK,fun r hr => peak_le hr fun u hu => ?_⟩
  exact (hK' _ hu.1).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (hm hu.1 hr hu.2) hδ.le))

theorem Absorbed.reduce (h : Absorbed S v) (hs : StripEntropy S M)
    (hw : ∀ r > (0:ℝ), 0 ≤ w r) (hm : MonotoneOn w (Ioi 0)) (hC : 0 ≤ C)
    (hb : ∀ r > (0:ℝ), v r ≤ C*(1 + peak S r + w r)) :
    Absorbed S w := by
  intro δ hδ
  let ε := min (1/2) (δ/2)
  have hε : 0 < ε := by unfold ε; positivity
  have h₁ : ε ≤ 1/2 := min_le_left ..
  have h₂ : ε ≤ δ/2 := min_le_right ..
  obtain ⟨K,hK,hK'⟩ := h (ε/(1+C)) (by positivity)
  have hp : ε/(1+C) * C ≤ ε := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [hε]
  refine ⟨2*K+1,by positivity,fun r hr => ?_⟩
  have hw' := hw r hr
  have ha := peak_nonneg hs hr
  have hmax : peak S r ≤ K + ε*(1+peak S r+w r) := by
    apply peak_le hr
    intro u hu
    have hq := (hb u hu.1).trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add le_rfl (peak_mono hs hu.1 hr hu.2))
        (hm hu.1 hr hu.2)) hC)
    refine (hK' u hu.1).trans (add_le_add le_rfl ?_)
    exact (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ ε/(1+C))).trans
      ((mul_assoc ..).symm.le.trans (mul_le_mul_of_nonneg_right hp (by positivity)))
  exact (le_peak hs hr le_rfl).trans (by
    linarith only [hmax,h₁,mul_le_mul_of_nonneg_right h₁ ha,
      mul_le_mul_of_nonneg_right h₂ hw'])

theorem Absorbed.uniform (h : Absorbed S v) (hs : StripEntropy S M) (hC : 0 ≤ C)
    (hb : ∀ r > (0:ℝ), v r ≤ C*(1 + peak S r)) :
    ∃ K ≥ (0:ℝ), ∀ r > (0:ℝ), excess S r (8*r) ≤ K := by
  have hw : Absorbed S (fun _ => 0) :=
    h.reduce hs (fun _ _ => le_rfl) (fun _ _ _ _ _ => le_rfl) hC
      (fun r hr => by simpa only [add_zero] using hb r hr)
  simpa only [mul_zero,add_zero] using hw 1 one_pos

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse.Bootstrap
end
