module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Budget.Bond
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Budget.Power
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Orbit.Select

/-! Choose an outer distance, then a sufficiently fine thermal row, and only then maximize
over the full orbit of the outer dipole, its center and the observation width. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical Filter
open Detect (Row)
open NonGaussian (betaChi)
open Rigid.Local (Flip)
open Rigid.Local.Flip (act zero zero_act)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {hS : IsRawField S} {p : RealTest}
    {u : ℕ → ℕ} {P Q : FieldLaw 2} {η : ℝ}

private theorem light (hz : Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) 1) atTop (𝓝 0))
    (L J : ℕ) (hJ : 0 < J) :
    ∀ᶠ i in atTop, ((1024*(L*u i):ℕ):ℝ) * m (coupling ν (u i)) ≤ 1 ∧
      ((L*u i:ℕ):ℝ) * m (coupling ν (u i)) ≤ (J:ℝ)⁻¹ := by
  have h := hz.const_mul (L:ℝ)
  rw [mul_zero] at h
  have hj : 0 < (J:ℝ) := Nat.cast_pos.mpr hJ
  filter_upwards [h.eventually_le_const (by norm_num : (0:ℝ) < 1/1024),
    h.eventually_le_const (inv_pos.mpr hj)] with i h₁ h₂
  simp only [rate] at h₁ h₂
  simp only [coupling,Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
  exact ⟨by linarith only [h₁],h₂⟩

theorem pick_datum (b : Insertion.Base ν S hS p) (h : HeatedLimit ν S p (Unit.T ν) 1 u Q P)
    (hz : Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) 1) atTop (𝓝 0))
    (hg : Reheat.Strict (Reheat.profile P) η) (hL : Large P)
    (good : ℕ → ℕ → Prop) (he : ∀ L, ∀ᶠ i in atTop, good L i)
    (J : ℕ) (hJ : 0 < J) :
    ∃ L i, good L i ∧ Nonempty (Datum ν (u i) L J) := by
  obtain ⟨k,hk,A,hA,hseed⟩ := seeds b h hz hg hL
  obtain ⟨t,_,C,hC,hav⟩ := available
  obtain ⟨B,_,hB⟩ := uniform_bond b h zero_lt_one hz hg 128 (by norm_num : (0:ℝ) < 1/32)
  obtain ⟨s,hd,hs,hw,hr,hc,hb⟩ := (hseed.and_eventually
    ((eventually_ge_atTop 32).and ((width_top.eventually_ge_atTop k).and
      ((room_for_peak hA hk ((2*(J:ℝ))^(95/32:ℝ)*C)).and ((cost_at_peak hA hk hJ B).and hB))))).exists
  let L := width s
  have ht := h.strict.tendsto_atTop
  have hband := Reheat.eventually_band (b.recovers.tendsto_T b.free b.nonzero) zero_le_one ht
  obtain ⟨i,⟨x,y,hxy⟩,hi,hbi,hiJ,hit,hβ,hm,hm'⟩ := (hd.and ((he L).and (hb.and
    ((ht.eventually_ge_atTop J).and ((ht.eventually_ge_atTop t).and
      (hband.and (light hz L J hJ))))))).exists
  have hn := h.pos i
  have hμ : Row (coupling ν (u i)) (state ν (u i)) := ⟨hβ,rfl⟩
  have hu : k*u i ≤ L*u i := Nat.mul_le_mul_right _ hw
  have hl : u i ≤ k*u i := Nat.le_mul_of_pos_left _ hk
  have ha (g : Flip) : Available (coupling ν (u i)) (state ν (u i))
      (act g x) (act g y) (u i) (L*u i) C :=
    hav _ _ hμ _ (hit.trans (hl.trans hu)) hm _ _ ((hxy.shell.flip g).distant hs) _ hn
  have ha' := (ha zero).price 0 (mem_box_norm.mpr (by rw [norm_zero]; positivity)) _ hl hu
  simp only [zero_act,sub_zero] at ha'
  have hs' : ((L*u i:ℕ):ℝ)/(k*u i:ℕ) = (L:ℝ)/k := by
    rw [Nat.cast_mul,Nat.cast_mul,mul_div_mul_right _ _ (Nat.cast_pos.mpr hn : (0:ℝ) < u i).ne']
  obtain ⟨g,z,R,N,_,hR,hN,hp,hf,hz'⟩ := select_orbit (J := J) hn hk hC ha hu
    (hxy.lower C hC.le ha') (by rw [hs']; exact hr)
  have hh := hxy.shell.flip g
  exact ⟨L,i,hi,⟨_,_,R,N,hJ,hiJ,hR,hp,hf,hh.outside hs hn hz',
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hR) (m_nonneg (Length.in_band hβ))).trans hm',
    hh.bond_bound h hμ (Unit.p_pos b.free _) hs hz' hbi hp.positive
      (hc.trans (mul_le_mul_of_nonneg_left hN (by positivity)))⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum
