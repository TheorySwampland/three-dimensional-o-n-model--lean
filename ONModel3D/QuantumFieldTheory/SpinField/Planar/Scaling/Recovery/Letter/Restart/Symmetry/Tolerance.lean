module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Symmetry.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Symmetry.Space.Shape
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Symmetry.Threshold
import Mathlib.Tactic.Linarith

/-! The reflection-symmetric bin shift and the harmonic replacement
each consume one fourth of the terminal tolerance. Keep the other
half for later perturbations of the reports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry

open MeasureTheory StatisticalMechanics Filter NonGaussian Critical
open Stress.Fixed Stress.Fixed.Construction.Mesh.Root
open Quantize (Plan)
open Piece (Row Heights)
open Letter.Window (Near)
open Layer.Band (domain)
open Change (free factor)
open Metric
local notation "Ω" => SpinConfiguration 2

open UniqueCFT.Report (Law)
open Signed (Compatible)
open Layer.Match

variable {ν : ProbabilityMeasure Ω} {η K ε : ℝ}

theorem plan (q r : ℕ) {R d δ : ℝ} (hR : 0 < R) (hd : 0 < d) (hδ : 0 < δ) :
    ∃ (S : Finset unitInterval) (P : Plan ↥S (volume : Measure unitInterval)),
      (P.power (Piece.Index q)).Accurate R d ∧
      Quantize.Shift.constant (Row q r) * (2*(P.m:ℝ))⁻¹ ≤ δ := by
  have hc := Quantize.Shift.constant_pos (Row q r)
  obtain ⟨S,P,hP⟩ := Grid.plan q hR (lt_min hd (div_pos hδ hc))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hP.2.2
  refine ⟨S,P,⟨fun x y h => (hP.1 x y h).trans_le (min_le_left _ _),hP.2.1,h₁⟩,?_⟩
  have hm : 0 < (P.m:ℝ) := Nat.cast_pos.mpr P.size
  have hl : (2*(P.m:ℝ))⁻¹ ≤ (P.m:ℝ)⁻¹ := by
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le hm (by linarith)
  rw [mul_comm]
  exact (le_div_iff₀ hc).mp (hl.trans h₂.le)

theorem bumped (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hη : 0 < η) (hK : 0 < K)
    (hg : ∀ s, Charge.Regular (boxSum ν) (3/2 + η) K s)
    (hA : Scaling.Equator.Window.Ramp.Shell.Average ν) (hε : 0 < ε) :
    ∃ (q r : ℕ) (m : ℝ) (S : Finset unitInterval) (P : Plan ↥S (volume : Measure unitInterval))
      (t : ℝ) (f : Row q r → RealTest) (l : ℕ) (s d : ℝ),
      0 < q ∧ 0 < r ∧ 0 < t ∧ Bump.Shape t f ∧
      (∀ (u : Space) j x, f (row q r u j) (point u x) = f j x) ∧ 0 < s ∧ 0 < d ∧
      ∀ᶠ L : ℕ in atTop, ∀ (c : Site) (n : ℕ), 4 ≤ n →
      ∀ Q : Sensor ((P.power (Piece.Index q)).Alphabet (Row q r × Fin 2)) c L,
        Q.Close (Bump.reader ν c L f (Harmonic.rule (shifted P q r m) l s)
          (Harmonic.continuous _ _ _)) (domain n) d → Q.Small n (domain n) ε := by
  obtain ⟨q,r,m,t,R,d,δ,hq,hr,hm,hp,hb,hR,hd,hδ,h⟩ :=
    resolved hν ht hη hK hg hA hε
  obtain ⟨f,hf,he⟩ := shape hp hb
  obtain ⟨S,P,hP,hb'⟩ := plan q r hR hd (half_pos (half_pos hδ))
  obtain ⟨l,s,_,hs,hc⟩ := Harmonic.close (P.power (Piece.Index q)) hν hm hf
    (half_pos (half_pos hδ))
  refine ⟨q,r,m,S,P,t,f,l,s,δ/2,hq,hr,hp,hf,he,hs,half_pos hδ,?_⟩
  filter_upwards [h (P.power (Piece.Index q)) hP hf] with L hL c n hn Q hQ
  have hx := harmonic_close (ν := ν) P m f l s c L (domain n) hb'
  apply hL c n hn Q
  simpa only [add_halves] using hQ.triangle (hx.triangle (hc c L (domain n)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry
end
