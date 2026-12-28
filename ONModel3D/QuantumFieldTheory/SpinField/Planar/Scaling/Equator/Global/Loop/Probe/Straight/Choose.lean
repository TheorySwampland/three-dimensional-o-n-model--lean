module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Core

/-! At a fixed time window first choose an arm, and only then a
finite set of angles. A cheap member may depend on the mesh. Each
estimate holds before taking any limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Inner
open UniqueCFT.Entropy.Sweep.Inner.Saturation (armSecant)
open Window.Pulse
open Potential.Radial (armDifference shortfall)
open Front (core mask mask_valid core_mask)
open Potential (mass angles Radial)

variable {S : Finset Sweep.Site → ℝ} {g : ℝ → ℝ → ℝ} {b : ℕ → ℝ}
    {M B T a v ε : ℝ} {t : ℕ → ℝ} {f : ℝ → ℝ} {k : ℕ}

theorem mass_bound {p q r : ℝ → ℝ} (hp : IntegrableOn p (Potential.band k))
    (hq : IntegrableOn q (Potential.band k)) (hr : IntegrableOn r (Potential.band k)) :
    (∫ s in Potential.band k, p s - r s) ≤
      mass k (fun s => p s - q s) + mass k (fun s => q s - r s) := by
  have hu : IntegrableOn (fun s => |p s - q s|) (Potential.band k) := (hp.sub hq).abs
  have hv : IntegrableOn (fun s => |q s - r s|) (Potential.band k) := (hq.sub hr).abs
  rw [mass,mass,← integral_add hu hv]
  refine setIntegral_mono_on (hp.sub hr) (hu.add hv) measurableSet_Icc ?_
  intro s _
  exact (sub_add_sub_cancel (p s) (q s) (r s)).symm.le.trans
    (add_le_add (le_abs_self _) (le_abs_self _))

theorem mass_triangle {p q r : ℝ → ℝ} (hp : IntegrableOn p (Potential.band k))
    (hq : IntegrableOn q (Potential.band k)) (hr : IntegrableOn r (Potential.band k)) :
    mass k (fun s => p s - r s) ≤
      mass k (fun s => p s - q s) + mass k (fun s => q s - r s) := by
  have hu : IntegrableOn (fun s => |p s - q s|) (Potential.band k) := (hp.sub hq).abs
  have hv : IntegrableOn (fun s => |q s - r s|) (Potential.band k) := (hq.sub hr).abs
  rw [mass,mass,mass,← integral_add hu hv]
  exact setIntegral_mono_on (hp.sub hr).abs (hu.add hv) measurableSet_Icc
    fun s _ => abs_sub_le _ _ _

theorem Expense.choose (h : Expense S g b) (hb : Potential.Aperture b B)
    (hs : StripEntropy S M) (hT : T ≤ k) (ha : 0 < a) (hv : 0 < v)
    (hg : ∀ j i, IntegrableOn (fun s => g (b j) (t i+s)) (Potential.band k))
    (hf : IntegrableOn f (Potential.band k))
    (hl : Radial (g ∘ b) t f) (hε : 0 < ε)
    (ht : ∀ᶠ i in atTop,
      mass k (fun s => f s - armDifference (arm S) (Tube.reading S) v (t i) s) ≤ ε/8) :
    ∀ᶠ i in atTop, Turn.reading S T a (v/2) (t i) ≤ ε := by
  obtain ⟨D,u,hu,hu',hc⟩ := h k
  have hj : Potential.Radial.LogCost (fun j i => u j (t i)) :=
    ⟨fun j i => hu j (t i),D,fun m => .of_forall fun i => hu' m (t i)⟩
  have hpow (p : ℝ) (hp : 0 < p) : Tendsto (fun j => b j ^ p) atTop (𝓝 0) := by
    simpa only [zero_rpow hp.ne'] using
      (hb.small.mono_right nhdsWithin_le_nhds).rpow_const (.inr hp.le)
  have hd := (hpow (1/32) (by norm_num)).const_mul D
  rw [mul_zero] at hd
  have he : 0 < ε/8 := by positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hc.and ((hd.eventually_le_const he).and
    (((hpow (1/16) (by norm_num)).eventually_le_const hv).and
      (((hb.small.mono_right nhdsWithin_le_nhds).eventually_le_const ha).and
        (eventually_curry_iff.mp ((hl k).eventually_le_const he))))))
  obtain ⟨m,hm⟩ := hj.choose N (show 0 < ε/32 by positivity)
  have hlate := (eventually_all_finset (Finset.Ico N m)).mpr
    (fun j hmem => (hN j (Finset.mem_Ico.mp hmem).1).2.2.2.2)
  filter_upwards [hm,ht,hlate] with i hi hi' hg'
  obtain ⟨j,hmem,hcheap⟩ := hi
  obtain ⟨hcost,herr,hlength,hangle,_⟩ := hN j (Finset.mem_Ico.mp hmem).1
  have hw := (half_le_self (hb.valid j).1.le).trans hangle
  have hi : IntegrableOn (armDifference (arm S) (Tube.reading S) v (t i)) (Potential.band k) :=
    (arm_integrable hs hv _ _).sub (reading_integrable hs _ _)
  have hmass := (mass_bound (hg j i) hf hi).trans (add_le_add (hg' j hmem) hi')
  refine (window_le hs (hb.valid j).1 hw hlength hT (hg j i)).trans ?_
  linarith only [hmass,hcost (t i),herr,hcheap]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight
end
