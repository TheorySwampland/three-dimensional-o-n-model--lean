module

public import UniqueCFT.Analysis.Modular.Bisognano.Transform
import Mathlib.Tactic.Ring

/-! Compact packets for a curvilinear change of coordinates. The phase is
linear only in momentum. Its inverse differential in position is allowed
to depend smoothly on position and on the complex parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Tube

open Complex MeasureTheory Filter Set
open UniqueCFT.Modular.Bisognano (Flat partialAt Amplitude)
open scoped ContDiff Topology
open UniqueCFT.Modular.Bisognano (compact_smooth compact_entire compact_derivative)

variable {m : ℕ} {K : Set (Flat m)} {g : ℂ → Flat m → ℂ}

structure Phase (m : ℕ) where
  angle : ℂ → Flat m → Flat m → ℂ
  smooth : ContDiff ℝ ∞ (fun q : ℂ × Flat m × Flat m => angle q.1 q.2.1 q.2.2)
  entire : ∀ p x, Differentiable ℂ (fun z => angle z p x)
  momentum : ∀ z x, ∃ L : Flat m →L[ℝ] ℂ, ∀ p, angle z p x = L p
  inverse : ∀ i : Fin m, ∃ B : Fin m → ℂ → Flat m → ℂ,
    (∀ j, ContDiff ℝ ∞ (B j).uncurry) ∧
    ∀ z p x, (p i : ℂ) = ∑ j, B j z x * partialAt j (angle z p) x

/-- Smooth amplitudes have fixed compact support throughout the continuation. -/
structure Weight (K : Set (Flat m)) (g : ℂ → Flat m → ℂ) : Prop where
  compact : IsCompact K
  smooth : ContDiff ℝ ∞ g.uncurry
  support : ∀ z, tsupport (g z) ⊆ K

theorem Weight.slice (h : Weight K g) (z : ℂ) : Amplitude K (g z) :=
  ⟨h.compact,h.smooth.comp (contDiff_const.prodMk contDiff_id),h.support z⟩

theorem Weight.mul (h : Weight K g) {B : ℂ → Flat m → ℂ} (hb : ContDiff ℝ ∞ B.uncurry) :
    Weight K (fun z x => B z x * g z x) :=
  ⟨h.compact,hb.mul h.smooth,fun z => (tsupport_mul_subset_right (f := B z)).trans (h.support z)⟩

/-- Momentum derivatives only introduce scalar factors entire in the parameter. -/
structure AnalyticWeight (K : Set (Flat m)) (g : ℂ → Flat m → ℂ) : Prop extends Weight K g where
  entire : ∀ x, Differentiable ℂ (fun z => g z x)

namespace Phase

variable (P : Phase m)

def plane (z : ℂ) (p x : Flat m) : ℂ := exp (P.angle z p x)

theorem plane_smooth :
    ContDiff ℝ ∞ (fun q : ℂ × Flat m × Flat m => P.plane q.1 q.2.1 q.2.2) :=
  P.smooth.cexp

theorem plane_position (z : ℂ) (p : Flat m) : ContDiff ℝ ∞ (P.plane z p) :=
  P.plane_smooth.comp (show ContDiff ℝ ∞ (fun x : Flat m => (z,p,x)) by fun_prop)

theorem plane_dx (z : ℂ) (p x : Flat m) (j : Fin m) :
    partialAt j (P.plane z p) x = P.plane z p x * partialAt j (P.angle z p) x := by
  have h : ContDiff ℝ ∞ (P.angle z p) :=
    P.smooth.comp (show ContDiff ℝ ∞ (fun x : Flat m => (z,p,x)) by fun_prop)
  unfold partialAt plane
  rw [((h.differentiable (by simp) x).hasFDerivAt.cexp).fderiv]
  rfl

def transform (K : Set (Flat m)) (g : ℂ → Flat m → ℂ) (z : ℂ) (p : Flat m) : ℂ :=
  ∫ x in K, P.plane z p x * g z x

theorem transform_full (h : Weight K g) (z : ℂ) (p : Flat m) :
    P.transform K g z p = ∫ x, P.plane z p x * g z x := by
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport (g z) from fun h₀ => hx (h.support z h₀)),mul_zero]

theorem transform_smooth (h : Weight K g) :
    ContDiff ℝ ∞ (P.transform K g).uncurry := by
  apply compact_smooth (F := fun q : ℂ × Flat m => fun x => P.plane q.1 q.2 x * g q.1 x) h.compact
  exact (P.plane_smooth.comp (by fun_prop :
    ContDiff ℝ ∞ (fun q : (ℂ × Flat m) × Flat m => (q.1.1,q.1.2,q.2)))).mul
      (h.smooth.comp (contDiff_fst.fst.prodMk contDiff_snd))

theorem transform_entire (h : AnalyticWeight K g) (p : Flat m) :
    Differentiable ℂ (fun z => P.transform K g z p) := by
  refine compact_entire (F := fun z x => P.plane z p x * g z x) h.compact ?_
    (fun x => (P.entire p x).cexp.mul (h.entire x))
  exact (P.plane_smooth.comp (by fun_prop :
    ContDiff ℝ ∞ (fun q : ℂ × Flat m => (q.1,p,q.2)))).mul h.smooth

def insert (i : Fin m) (g : ℂ → Flat m → ℂ) (z : ℂ) (x : Flat m) : ℂ :=
  P.angle z (Pi.single i 1) x * g z x

theorem insert_weight (h : AnalyticWeight K g) (i : Fin m) :
    AnalyticWeight K (P.insert i g) := by
  refine ⟨h.toWeight.mul (B := fun z x => P.angle z (Pi.single i 1) x) ?_,
    fun x => (P.entire _ x).mul (h.entire x)⟩
  exact P.smooth.comp (show ContDiff ℝ ∞
    (fun q : ℂ × Flat m => (q.1,Pi.single i (1:ℝ),q.2)) by fun_prop)

theorem transform_partial (h : Weight K g) (z : ℂ) (p : Flat m) (i : Fin m) :
    partialAt i (P.transform K g z) p = P.transform K (P.insert i g) z p := by
  have hd : ContDiff ℝ ∞ (fun q : Flat m × Flat m => P.plane z q.1 q.2 * g z q.2) :=
    (P.plane_smooth.comp (by fun_prop :
      ContDiff ℝ ∞ (fun q : Flat m × Flat m => (z,q.1,q.2)))).mul
      ((h.slice z).smooth.comp contDiff_snd)
  unfold partialAt transform
  rw [compact_derivative (F := fun u x => P.plane z u x * g z x) h.compact hd]
  apply integral_congr_ae
  filter_upwards with x
  obtain ⟨L,hL⟩ := P.momentum z x
  simp only [plane,insert,hL]
  rw [((L.hasFDerivAt.cexp).mul_const (g z x)).fderiv]
  change g z x * (exp (L p) * L (Pi.single i 1)) = _
  ring

end Phase
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Tube
