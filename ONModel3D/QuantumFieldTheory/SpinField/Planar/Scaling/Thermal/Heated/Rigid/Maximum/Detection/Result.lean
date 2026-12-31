module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Scale.Finite
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Detection.Diagonal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Detection.Sharp

/-! A primary maximum has a separated pair with a uniformly positive normalized reading. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Run

open Critical Filter Stress StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length.Weak (level)
open Heat (cosine)

theorem visible {ν : Collision.State} (s : Run ν) : s.Visible := by
  obtain ⟨K,hK,ε,θ,hε,hθ,he⟩ := detected_mean
  obtain ⟨D,hD,hc⟩ := cost_mean
  let δ := min 1 ((ε/2)^2/(27*D))
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : 27*δ*D ≤ (ε/2)^2 := by
    have hl : δ ≤ (ε/2)^2/(27*D) := min_le_right ..
    linarith only [(le_div_iff₀ (by positivity : (0:ℝ) < 27*D)).mp hl]
  have ht : Tendsto (fun i => (s.R i:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp s.late_R
  have hg := gain_pos (by decide : 0 < (48:ℕ))
  have h : ∀ᶠ i in atTop, ∃ x y : Site, x ∈ box (12*s.R i) ∧ y ∈ box (12*s.R i) ∧
      δ * s.R i ≤ ‖x-y‖ ∧ ε/2*gain 48 * level (s.seq.β i) (12*s.R i)^2 ≤
        s.seq.l i (cosine (dipole x y)) := by
    filter_upwards [s.late_R.eventually he,s.late.eventually_ge_atTop K,
      ht.eventually_ge_atTop (1/δ),s.small.eventually_le_const
        (by positivity : (0:ℝ) < min θ (1/24))] with i hi hj hr hm
    let d := s.d i
    have hR : 0 < s.R i := d.large
    have hm' : (s.R i:ℝ) * m (coupling ν (s.n i)) ≤ min θ (1/24) := d.mass.trans hm
    have hb := hi _ _ _ _ _ _ _ d.peak hj (hm'.trans (min_le_left ..))
    have ha := hc _ d.peak.row.band (12*s.R i) (by omega) (by
      push_cast
      linarith only [hm'.trans (min_le_right ..)])
    have hn := d.peak.positive
    have hN := mul_pos hn hg
    have hp := price_mean hN.le d.peak.row (by omega : 2*(12*s.R i)+1 ≤ 48*s.R i)
      (d.peak.multiple hR (by decide) (hK.trans hj)) ha
    have hu : δ * (s.R i:ℝ) ≤ δ * ((12*s.R i:ℕ):ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) hδ.le
    have hl : 1 ≤ δ * (s.R i:ℝ) := by rw [mul_comm]; exact (div_le_iff₀ hδ).mp hr
    obtain ⟨p,hp',hp''⟩ := away hδ (min_le_left ..) (hl.trans hu) hε hN.le hd hp hb
    refine ⟨_,_,p.1.property,p.2.property,hu.trans hp',?_⟩
    exact (le_div_iff₀ hn).mpr ((le_of_eq (by rw [show s.seq.β i = coupling ν (s.n i) from rfl]; ring)).trans hp'')
  obtain ⟨t,ht'⟩ := eventually_atTop.mp h
  choose! x y hxy using ht'
  exact ⟨δ,hδ,ε/2*gain 48,by positivity,x,y,eventually_atTop.mpr ⟨t,hxy⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Run
