module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Conclusion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Higher.Pieces
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Local.Shift
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Record.Centre

/-! A single translated observation window has a uniform moment bound,
independent of its radius down to lattice scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed
open Detect (Row)
open NonGaussian (betaChi)
open Truncate (Strong)
open Truncate.IR (shiftedRead translated_reader)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {s : Sequence ν} {K : ℕ}

private theorem fits {z : Site} {n r R : ℕ} (hz : z ∈ box n) (hr : 0 < r) (h : n+r ≤ R) :
    Inside R R (fun _ : Unit => z) (fun _ => r) := by
  have hm (a b : ℕ) (hab : n+a ≤ b) : move z (box a) ⊆ box b := by
    intro w hw
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hw
    exact mem_box_norm.mpr ((norm_add_le z u).trans
      ((add_le_add (mem_box_norm.mp hz) (mem_box_norm.mp hu)).trans (by exact_mod_cast hab)))
  exact ⟨fun _ _ => ⟨hr,fun _ he => (he (Subsingleton.elim _ _)).elim⟩,
    fun _ => hm _ _ (by omega),fun _ => hm _ _ h,fun _ => hm _ _ (by omega)⟩

theorem Sequence.Bounds.windows (hs : s.Bounds) (b : Insertion.Base ν S hS p) (K : ℕ) :
    ∃ D > (0:ℝ), ∀ᶠ i in atTop, ∀ z ∈ box (K*s.n i), ∀ r : ℕ, 0 < r → r ≤ s.n i →
      Reader (s.β i) r (shiftedRead (s.l i) z) ∧
      Strong (s.β i) 128 (shiftedRead (s.l i) z) r D := by
  obtain ⟨C,hC,h⟩ := Higher.pieces
  obtain ⟨N,hN,hb⟩ := hs.bound (K+1) (by omega)
  refine ⟨N*C,mul_pos hN (zero_lt_one.trans_le hC),?_⟩
  filter_upwards [s.rows b,hb,hs.reader (K+1) (by omega)] with i hi h₀ h₁ z hz r hr hr'
  have hR : K*s.n i + r ≤ (K+1)*s.n i := by rw [add_mul,one_mul]; omega
  refine ⟨translated_reader h₁ hz hR,fun X hX hd => ?_⟩
  have hβ := Length.in_band hi.band
  have ht := h _ ⟨hβ.1.le,hβ.2⟩ _ _ _ _ 128 (by decide) (by omega) hN.le h₁ h₀
    Unit (fun _ => z) (fun _ => r) (fun _ => X) (fits hz hr hR) (fun _ => hX) (fun _ => hd)
  simpa [shiftedRead,Function.comp_def,mul_assoc] using ht

theorem Sequence.Bounds.power (hs : s.Bounds) (b : Insertion.Base ν S hS p)
    {v u : ℕ → ℕ} {z : ℕ → Site} (hv : Tendsto v atTop atTop) (hu : ∀ i, 0 < u i)
    (hz : ∀ᶠ i in atTop, z i ∈ box (K*s.n (v i)))
    (ht : Tendsto (fun i => (u i:ℝ) / s.n (v i)) atTop (𝓝 0)) :
    (∀ᶠ i in atTop, Reader (s.β (v i)) (2*u i) (shiftedRead (s.l (v i)) (z i))) ∧
    Ground.Power u (s.β ∘ v) (fun i => shiftedRead (s.l (v i)) (z i)) 0 := by
  obtain ⟨D,hD,h⟩ := hs.windows b K
  have hw (k : ℕ) (hk : 2 ≤ k) : ∀ᶠ i in atTop,
      Reader (s.β (v i)) (k*u i) (shiftedRead (s.l (v i)) (z i)) ∧
      Strong (s.β (v i)) 128 (shiftedRead (s.l (v i)) (z i)) (k*u i) D := by
    have hh := ht.const_mul (k:ℝ)
    rw [mul_zero] at hh
    filter_upwards [hh.eventually_le_const zero_lt_one,hv.eventually h,hz] with i hi he hz'
    rw [← mul_div_assoc,div_le_iff₀ (Nat.cast_pos.mpr (s.pos _)),one_mul] at hi
    exact he _ hz' _ (Nat.mul_pos (by omega) (hu i)) (by exact_mod_cast hi)
  refine ⟨(hw 2 le_rfl).mono fun _ h => h.1,D,hD,fun k hk => ?_⟩
  rw [Real.rpow_zero,mul_one]
  exact (hw k hk).mono fun _ h => h.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local
end
