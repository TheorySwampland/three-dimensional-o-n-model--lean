module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Low.Selection

/-! Transfer both one-sided inequalities by the marked identities. No finite-rank assertion is imposed at a moving law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Low

open Filter
open Network.Flow.Cut (probe synth synth_apply expansion expansion_apply weighted)
open scoped Topology RealInnerProductSpace

open Critical Stress Network.Flow
open Critical.Interaction (Kernel)
open Equator.Rigid (normalizedKernel)
open Network.Eliminate (low)
open Stress.Insertion.Radial (Band UnitRadius flow band_lower band_invariant band_mono)
open Stress.Multiple.Expansion (modes orthogonal_decay)

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ p q B a b d D M : ℝ} {m : ℕ}

abbrev dim (Q : FieldLaw 2) (Δ d : ℝ) := Module.finrank ℝ (low Q Δ d)

theorem base (s : Spectrum Q Δ) (hB : 1 < B) (hd : d < p)
    (hD : 0 ≤ D) (he : low Q Δ D = low Q Δ d) (hb : (B⁻¹)^D < b) :
    ∃ (x : Fin (dim Q Δ d) → Cut.Combination) (w : Fin (dim Q Δ d) → ℝ),
      ‖radial (normalizedKernel Q) Δ B - expansion (Cut.reference Q Δ ∘ x) w‖ < b ∧
        Positive (matrix (radial (normalizedKernel Q) Δ B) ((B⁻¹)^p)
          (Cut.reference Q Δ ∘ x)) := by
  have hc := s.system.geometry.conformal
  have ho := s.system.geometry.bounded
  have ht := unit_inv hB
  let _ := s.system.finite d
  let e := modes hc ho (s.system.finite d)
  let T := radial (normalizedKernel Q) Δ B
  let u := fun i => (e.basis i).val
  let w := fun i => (B⁻¹)^(e.degree i)
  have hT (i) : T (u i) = w i • u i := e.law i _ ht
  have hr : ‖T-expansion u w‖ < b := by
    rw [← Cut.expansion_projection e.basis hT]
    refine lt_of_le_of_lt (Cut.projection_remainder ?_ (Real.rpow_nonneg ht.1.le _)) hb
    intro y hy
    have hy' : y ∈ (low Q Δ D)ᗮ := by rw [he]; exact hy
    exact orthogonal_decay hc ho hD ht hy'
  have hp : Positive (matrix T ((B⁻¹)^p) u) :=
    diagonal hT (e.basis.orthonormal.comp_linearIsometry (low Q Δ d).subtypeₗᵢ) fun i =>
      Real.rpow_lt_rpow_of_exponent_gt ht.1 (inv_lt_one_of_one_lt₀ hB)
        ((e.range i).2.trans_lt hd)
  obtain ⟨x,hx,hx'⟩ := select (Cut.reference_dense Q Δ) hr hp
  exact ⟨x,w,hx,hx'⟩

structure Evidence (K : Kernel 2) (Δ B p b M : ℝ) (x : Fin m → Cut.Combination)
    (w : Fin m → ℝ) : Prop where
  upper : ‖radial K Δ B - expansion (labels K Δ ∘ x) w‖ ≤ b
  lower : Positive (matrix (radial K Δ B) ((B⁻¹)^p) (labels K Δ ∘ x))
  synthesis : ‖weighted (labels K Δ ∘ x) w‖ ≤ M
  analysis : ‖probe (labels K Δ ∘ x)‖ ≤ M

variable {I : Type*} {l : Filter I} [l.NeBot] {k : I → Kernel 2} {δ : I → ℝ}

theorem transfer (s : Spectrum Q Δ) (ha : Arbitrary l k δ Q Δ)
    (hd : d < p) (hq : q < D) (hD : 2 ≤ D) (he : low Q Δ D = low Q Δ d) :
    ∃ B > (1:ℝ), ∃ b > (0:ℝ), b < (B⁻¹)^q ∧ ∃ M ≥ (1:ℝ),
      ∃ (x : Fin (dim Q Δ d) → Cut.Combination) (w : Fin (dim Q Δ d) → ℝ),
      ∀ᶠ i in l, Evidence (k i) (δ i) B p b M x w := by
  obtain ⟨B,hB,r,hr,hr',n,c,f,h⟩ := ha D hD
  have h₁ := one_lt_two.trans hB
  have ht := unit_inv h₁
  obtain ⟨b,hb,hb'⟩ := exists_between (Real.rpow_lt_rpow_of_exponent_gt ht.1
    (inv_lt_one_of_one_lt₀ h₁) hq)
  obtain ⟨x,w,hx,hx'⟩ := base s h₁ hd (zero_le_two.trans hD) he hb
  have hn := h.norm hr (hr'.trans hb) hx
  have hp := positive h hx'
  let u := fun i => labels (k i) (δ i) ∘ x
  let z := Cut.reference Q Δ ∘ x
  have hy (j) : Tendsto (fun i => ⟪u i j,u i j⟫) l (𝓝 ⟪z j,z j⟫) := h.pair _ _
  obtain ⟨A,_,hA⟩ := Cut.weighted_uniform (p := u) (z := z) hy w
  obtain ⟨L,_,hL⟩ := probe_norm (f := u) (z := z) hy
  refine ⟨B,h₁,b,hr.trans (hr'.trans hb),hb',max 1 (max A L),le_max_left _ _,x,w,?_⟩
  filter_upwards [hn,hp,hA,hL] with i hi hj hu hv
  exact ⟨hi,hj,hu.trans ((le_max_left A L).trans (le_max_right _ _)),
    hv.trans ((le_max_right A L).trans (le_max_right _ _))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Low
end
