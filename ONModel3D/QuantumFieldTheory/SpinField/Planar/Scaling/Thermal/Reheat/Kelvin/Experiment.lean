module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin.Pull

/-! Two inversion radii, the four-point word and one higher
balanced word at a time. A finite positive accumulation radius
may be chosen separately for each lower bound on the order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin

open Critical Critical.Interaction Filter QFTInfra.Foundation
open Infrared (zoom)
open scoped Topology

variable {S : LatticeFamily} {P : FieldLaw 2} {η c C r : ℝ} {m n : ℕ}

def Double (S : LatticeFamily) (P : FieldLaw 2) (m : ℕ) (r : ℝ) : Prop :=
  Trial S P m ∧ Trial S (zoom P (profile P) (Real.sqrt r)) m

def Sample (S : LatticeFamily) (P : FieldLaw 2) (k : ℕ) (r : ℝ) : Prop :=
  0 < r ∧ Double S P 2 r ∧ ∃ m ≥ k, Double S P m r

def Experiment (S : LatticeFamily) (P : FieldLaw 2) : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ s > (0:ℝ), ∃ᶠ r in 𝓝[≠] s, Sample S P k r

variable (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hP : P ∈ family S)

include hS hg hη hc hC hP

theorem Double.stable (h : Double S P m r) (hr : 0 < r) : Stable P m r := by
  have ht := Real.sqrt_pos.mpr hr
  have hQ := hg.zoom_mem hη hc hC hS hP ht
  have hi := h.1.inverts hS hP (hg.orbit hη hc hC hS hP).strict.positive
  have hj := h.2.inverts hS hQ (hg.orbit hη hc hC hS hQ).strict.positive
  simpa only [Real.mul_self_sqrt hr.le] using hi.stable hj hS hg hη hc hC hP ht

theorem Sample.entry (h : Sample S P (max n 2) r)
    (l : Fin (n+n) → Fin 2) {x : Config 2 (n+n)} (hx : Function.Injective x) :
    Equator.Magnetic.kernel P (n+n) l (r • x) =
      profile P r ^ n * Equator.Magnetic.kernel P (n+n) l x := by
  obtain ⟨hr,h₂,m,hm,ht⟩ := h
  have he := (ht.stable hS hg hη hc hC hP hr).agree
    (h₂.stable hS hg hη hc hC hP hr) hS hg hη hc hC hP hr
  have hu := Sparse.descend hS hg hη hc hP (hg.zoom_mem hη hc hC hS hP hr)
    (show n ≤ m by omega) he l x hx
  have hp := (hg.orbit hη hc hC hS hP).strict.positive r hr
  obtain ⟨_,_,_,ha⟩ := hP
  rw [Sparse.scale ha hS hr hp (ha.dilate hS hg hη hc hr hp) l hx,hu]

theorem Experiment.entry (h : Experiment S P) (hr : 0 < r)
    (l : Fin (n+n) → Fin 2) {x : Config 2 (n+n)} (hx : Function.Injective x) :
    Equator.Magnetic.kernel P (n+n) l (r • x) =
      profile P r ^ n * Equator.Magnetic.kernel P (n+n) l x := by
  obtain ⟨s,hs,ht⟩ := h (max n 2) (le_max_right _ _)
  have hf := Sparse.ray hS hP l hx
  have hk : AnalyticOnNhd ℝ (fun t => profile P t ^ n *
      Equator.Magnetic.kernel P (n+n) l x) (Set.Ioi 0) :=
    fun t ht => ((Sparse.profile_analytic hS hP t ht).pow n).mul analyticAt_const
  exact hf.eqOn_of_preconnected_of_frequently_eq hk isPreconnected_Ioi hs
    (ht.mono fun _ hu => hu.entry hS hg hη hc hC hP l hx) hr

theorem Experiment.fixed (h : Experiment S P) (t : ℝ) : action t P = P := by
  have hQ := hg.action_mem hη hc hC hS hP t
  apply Integral.Same.eq _ hS hg hη hc hC hQ hP
  rintro _ _ ⟨n,rfl⟩ l x hx
  have hr := Real.exp_pos t
  have hp := (hg.orbit hη hc hC hS hP).strict.positive _ hr
  obtain ⟨_,_,_,ha⟩ := hP
  have hb := ha.dilate hS hg hη hc hr hp
  exact mul_left_cancel₀ (pow_pos hp n).ne' ((Sparse.scale ha hS hr hp hb l hx).symm.trans
    (h.entry hS hg hη hc hC ⟨_,_,_,ha⟩ hr l hx))

theorem Experiment.scales (h : Experiment S P) : Scales P (axisDimension P) :=
  hg.scales_of_fixed hη hc hC hS hP (h.fixed hS hg hη hc hC hP)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin
end
