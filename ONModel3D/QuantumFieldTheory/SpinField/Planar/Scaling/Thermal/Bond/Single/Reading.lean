module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Template
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Realization

/-! Annular saturation, the transverse translation and the orientation
are scalar observations on the original lattices. Each fixed test
may be verified on its own cofinal subsequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian.Pairing (integrableWords_of_limit)
open scoped Topology InnerProductSpace

variable {ν : State} {S : LatticeFamily} {Q : FieldLaw 2} {p : RealTest}
    {hS : IsRawField S} {u : ℕ → ℕ} {Δ k : ℝ} {T : Template}

/-- A scalar readout can be tested on an arbitrarily late row
for each approximation index. -/
def Approx (x : ℕ → ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ m in atTop, ∃ᶠ i in atTop, |x m i - a| < ε

theorem Approx.tendsto {x : ℕ → ℕ → ℝ} {y : ℕ → ℝ} {a : ℝ}
    (ha : Approx x a) (ht : ∀ m, Tendsto (x m) atTop (𝓝 (y m))) :
    Tendsto y atTop (𝓝 a) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [ha _ (half_pos hε)] with m hm
  rw [Real.dist_eq]
  exact (le_of_tendsto_of_tendsto_of_frequently ((ht m).sub_const a).abs
    tendsto_const_nhds (hm.mono fun _ h => h.le)).trans_lt (half_lt_self hε)

def Reading (h : Uniqueness.Realizes ν S p u Q) (hS : IsRawField S)
    (T : Template) (Δ k : ℝ) : Prop :=
  let L (m i : ℕ) := read ν hS p (reciprocal (u i) (h.pos i)) (T.outer m)
  let F (X : ℕ → Test) (m i : ℕ) := read ν hS p (reciprocal (u i) (h.pos i)) (X m)
  Approx (fun m i => ‖L m i‖^2) 1 ∧
    Approx (fun m i => ⟪F T.inner m i,L m i⟫_ℝ) 1 ∧
    Approx (fun m i => ⟪L m i,F (resize Δ ⟨2,zero_lt_two⟩ ∘ T.outer) m i⟫_ℝ) k ∧
    Approx (fun m i => ⟪L m i,F (across ∘ T.outer) m i⟫_ℝ) (k^4) ∧
    ∃ H : Infrared.Dipole, H.Admissible ∧ H.Outside ∧
      ∃ c > (0 : ℝ), ∀ᶠ m in atTop, ∃ᶠ i in atTop,
        c ≤ ⟪L m i,pair ν hS p H (reciprocal (u i) (h.pos i))⟫_ℝ

theorem Reading.shape {h : Uniqueness.Realizes ν S p u Q} (ht : Reading h hS T Δ k)
    (hs : Scales Q Δ) : Shape (T.annulus Δ) Q Δ k ∧ Calibrated (T.annulus Δ) Q k := by
  obtain ⟨hn,hi,ha,hc,H,hH,hout,c,hpos,hpair⟩ := ht
  have hr (F : Test) := strong_read hS p h.pos ν Q F
  have hl := h.limit.1
  refine ⟨⟨hs,?_,?_,⟨?_,?_⟩,?_,?_⟩,?_⟩
  · intro a m
    rw [T.unit_inner,T.scaled_inner]
  · intro a m
    rw [T.unit_outer,T.scaled_outer]
  · simp only [Template.unit_outer]
    exact hn.tendsto fun m => tendsto_read_sq ν hS p hl (T.outer m)
  · simp only [Template.unit_outer,Template.unit_inner]
    exact hi.tendsto fun m => (hr (T.inner m)).inner hl (hr (T.outer m))
  · intro hQ
    refine ⟨H,hH,hout,c/2,half_pos hpos,?_⟩
    filter_upwards [hpair] with m hm
    rw [T.unit_outer]
    exact (half_lt_self hpos).trans_le (le_of_tendsto_of_tendsto_of_frequently
      tendsto_const_nhds ((hr (T.outer m)).inner hl (strong_pair hS H h.limit)) hm)
  · simp only [Template.unit_outer,T.scaled_outer Δ (⟨2,zero_lt_two⟩ : Spacing)]
    exact ha.tendsto fun m => (hr (T.outer m)).inner hl
      (hr (resize Δ ⟨2,zero_lt_two⟩ (T.outer m)))
  · simp only [Calibrated,Template.unit_outer]
    exact hc.tendsto fun m => (hr (T.outer m)).inner hl (hr (across (T.outer m)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single
end
