module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Sparse.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Sparse.Scale

/-! A single sampled degree at a time suffices. Each lower degree
can be tested on its own set of dilation factors accumulating anywhere
in the open positive axis. No exponent is required as input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Sparse

open Critical Critical.Interaction Filter QFTInfra.Foundation
open Length (Band)
open scoped Topology

variable {S : LatticeFamily} {P : FieldLaw 2} {η c C r : ℝ} {n : ℕ}

def Test (S : LatticeFamily) (P : FieldLaw 2) (k : ℕ) (r : ℝ) : Prop :=
  ∃ hr : 0 < r, ∃ m ≥ k, ∃ (b : ℕ → Band) (a z : ℕ → Spacing),
    Realization S b a z P ∧ Compare b a b (zoomMesh r hr ∘ a) m

def Samples (S : LatticeFamily) (P : FieldLaw 2) : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ s > (0:ℝ), ∃ᶠ r in 𝓝[≠] s, Test S P k r

variable (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hP : P ∈ family S)

include hS hg hη hc hC hP

theorem Test.entry (h : Test S P (max n 2) r)
    (l : Fin (n+n) → Fin 2) {x : Config 2 (n+n)} (hx : Function.Injective x) :
    Equator.Magnetic.kernel P (n+n) l (r • x) =
      profile P r ^ n * Equator.Magnetic.kernel P (n+n) l x := by
  obtain ⟨hr,m,hm,b,a,z,ha,ht⟩ := h
  have hp := (hg.orbit hη hc hC hS hP).strict.positive r hr
  have hb := ha.dilate hS hg hη hc hr hp
  have hQ : Infrared.zoom P (profile P) r ∈ family S := ⟨_,_,_,hb⟩
  have he := ht.agree hS hg hη hc ha hb (by omega)
  rw [scale ha hS hr hp hb l hx,descend hS hg hη hc hP hQ (show n ≤ m by omega) he l x hx]

theorem Samples.entry (h : Samples S P) (hr : 0 < r)
    (l : Fin (n+n) → Fin 2) {x : Config 2 (n+n)} (hx : Function.Injective x) :
    Equator.Magnetic.kernel P (n+n) l (r • x) =
      profile P r ^ n * Equator.Magnetic.kernel P (n+n) l x := by
  obtain ⟨s,hs,ht⟩ := h (max n 2) (le_max_right _ _)
  have hf := ray hS hP l hx
  have hk : AnalyticOnNhd ℝ (fun t => profile P t ^ n *
      Equator.Magnetic.kernel P (n+n) l x) (Set.Ioi 0) :=
    fun t ht => ((profile_analytic hS hP t ht).pow n).mul analyticAt_const
  exact hf.eqOn_of_preconnected_of_frequently_eq hk isPreconnected_Ioi hs
    (ht.mono fun _ hu => hu.entry hS hg hη hc hC hP l hx) hr

theorem Samples.fixed (h : Samples S P) (t : ℝ) : action t P = P := by
  have hQ := hg.action_mem hη hc hC hS hP t
  apply Integral.Same.eq _ hS hg hη hc hC hQ hP
  rintro _ _ ⟨n,rfl⟩ l x hx
  have hr := Real.exp_pos t
  have hp := (hg.orbit hη hc hC hS hP).strict.positive _ hr
  obtain ⟨_,_,_,ha⟩ := hP
  have hb := ha.dilate hS hg hη hc hr hp
  exact mul_left_cancel₀ (pow_pos hp n).ne' ((scale ha hS hr hp hb l hx).symm.trans
    (h.entry hS hg hη hc hC ⟨_,_,_,ha⟩ hr l hx))

theorem Samples.scales (h : Samples S P) : Scales P (axisDimension P) :=
  hg.scales_of_fixed hη hc hC hS hP (h.fixed hS hg hη hc hC hP)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Sparse
end
