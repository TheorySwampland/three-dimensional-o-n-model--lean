module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Probe.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Probe.Along
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Panel.Polynomial

/-! Uniform detection for arbitrary signed readers, including odd and axial projections. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Probe

open Critical Filter Finset MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed Stress.Fixed.Construction
open Detect (Row freeCube)
open Length.Weak (level level_pos)
open Panel (Point)
open scoped BigOperators

variable {β D N : ℝ} {ν : Collision.State} {m n p r R : ℕ}

open Panel (allowance allowance_pos envelope_square)
open Stress.Fixed.Construction.Displacement.Fold (polynomial)

variable {ε : ℝ}

private theorem polynomial_threshold (hp : 6 ≤ p) (he : Even p) (n : ℕ) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ᶠ r : ℕ in atTop, ∀ β ν, Row β ν → ∀ l N, 0 ≤ N →
      Reader β (48*r) l → Strong β p l (48*r) N → (r:ℝ)*Thermal.m β ≤ 1/24 →
      Small β l (12*r) n N δ → ∀ Y ∈ polynomial ν n (4*r), |l Y| ≤ ε*N := by
  have hA := allowance_pos n
  let d := ε / (((n:ℝ)+1)^2 * allowance n)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨D,hD,hE⟩ := envelope_square
  obtain ⟨δ,hδ,hu,hd',hc⟩ := choose_cut hD p n hd
  refine ⟨δ,hδ,?_⟩
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hδ
  filter_upwards [ht.eventually_ge_atTop 1,eventually_ge_atTop 1] with r hr hr' β ν hν l N hN
    hl hb hm hs Y hY
  have hδr : 1 ≤ δ * ((12*r:ℕ):ℝ) := hr.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (by omega)) hδ.le)
  have hfit : Fits β D (12*r) (48*r) :=
    hE β hν.band _ _ (by omega) (by omega) (by push_cast; linarith only [hm])
  refine (polynomial_bound hν hl (by omega) (mul_nonneg hd.le hN) (fun m hm' i => ?_)
    hY).trans_eq (by unfold d; field_simp)
  rw [show 3*(4*r) = 12*r by omega]
  exact tuple_sum hν hD (by omega) (by omega) hfit (by omega) he hN hl hb
    hδ hu hδr hd' hs hm' (hc m hm') i

/-- A finite list of degrees and one fixed separation suffice for every signed reader. -/
theorem tested (hp : 6 ≤ p) (he : Even p) (hε : 0 < ε) :
    ∃ n : ℕ, ∃ δ θ : ℝ, 0 < δ ∧ 0 < θ ∧ ∀ᶠ r : ℕ in atTop,
      ∀ β ν, Row β ν → ∀ l N, 0 ≤ N → Reader β (48*r) l → Strong β p l (48*r) N →
      (r:ℝ)*Thermal.m β ≤ θ → Small β l (12*r) n N δ → Tested l r (ε*N) := by
  obtain ⟨n,θ,hθ,hn⟩ := near (by decide : 17 ≤ 24) hp (half_pos hε)
  obtain ⟨δ,hδ,hd⟩ := polynomial_threshold hp he n (half_pos hε)
  refine ⟨n,δ,min θ (1/24),hδ,by positivity,?_⟩
  filter_upwards [hn,hd] with r hr hr' β ν hν l N hN hl hb hm hs X hX hx hu
  have ha := hr β ν hν (hm.trans (min_le_left ..))
  have h₀ : 2*(24*r) = 48*r := by omega
  obtain ⟨Y,hY,hy⟩ := ha l N hN (by rw [h₀]; exact hl) (by rw [h₀]; exact hb) X hX hx hu
  have hy' := hr' β ν hν l N hN hl hb (hm.trans (min_le_right ..)) hs Y hY
  simpa only [sub_zero] using (abs_sub_le (l X) (l Y) 0).trans
    ((add_le_add hy (show |l Y - 0| ≤ ε/2*N by rwa [sub_zero])).trans_eq
      (show N*(ε/2)+ε/2*N = ε*N by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Probe
