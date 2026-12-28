module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Stationary.Canonical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Field

/-! Test the lower endpoint of the magnetic singlet by the two
actual lattice charge patterns after subtracting the vacuum.
No mass of a spectral atom is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Stationary

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Equator.Rigid (normalizedKernel)
open scoped Topology InnerProductSpace

variable {ν : Collision.State} {S : LatticeFamily} {hS : IsRawField S} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {d Δ e : ℝ} {E : Type} [NormedAddCommGroup E]
    {x : E} {h : Uniqueness.Realizes ν S p u Q}

/-- The connected return can be tested at arbitrarily small
radii, and for each such radius only frequently on this row. -/
def Sees (h : Uniqueness.Realizes ν S p u Q) (d : ℝ) (x : E) : Prop :=
  ∃ c > (0 : ℝ), ∃ᶠ r : ℝ in 𝓝[>] 0, ∃ᶠ i in atTop,
    c * ‖x‖^2 * r^d ≤ connected (reciprocal (u i) (h.pos i)) r

theorem Sees.floor (hs : Sees h d x) (hx : x ≠ 0)
    (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0)
    (hb : Recovers ν hS p) (hd : Detected Q Δ e) : e ≤ d := by
  have ht := hb.scales hν hp h.cluster hd
  obtain ⟨L,μ,⟨r⟩,he,⟨C,hC⟩,_⟩ := hd
  obtain ⟨D,hD⟩ := canonical r hν hS hp h.cluster
  obtain ⟨c,hc,hfreq⟩ := hs
  have hn : 0 < c * ‖x‖^2 := mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hx))
  by_contra! hlt
  have hi := (Real.continuousAt_rpow_const 0 (e-d) (.inr (sub_nonneg.mpr hlt.le))).tendsto
  rw [Real.zero_rpow (sub_pos.mpr hlt).ne'] at hi
  have hh := (hi.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))).const_mul C
  rw [mul_zero] at hh
  obtain ⟨a,hf,⟨ha,hb'⟩,hC',hg⟩ := (hfreq.and_eventually
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one)).and
      (hC.and (hh.eventually_lt_const hn)))).exists
  have hl := connected_limit hν hS hp h (axial_pos r) ht ha hb'
  rw [← hD,Singlet.read_eq D ha hb'] at hl
  have hp' := le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds hl hf
  rw [he.radial ha hb'.le] at hC'
  rw [Real.rpow_sub ha,← mul_div_assoc,div_lt_iff₀ (Real.rpow_pos_of_pos ha d)] at hg
  exact hg.not_ge (hp'.trans hC')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Stationary
end
