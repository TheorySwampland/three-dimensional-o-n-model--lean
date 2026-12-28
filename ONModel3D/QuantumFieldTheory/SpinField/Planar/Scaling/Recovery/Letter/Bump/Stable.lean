module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Bump.Approximation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Piece

/-! Select a fixed smooth family with strict support, retaining a
positive stability margin for the measured finite letters. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter

open MeasureTheory Filter NonGaussian Critical
open Stress.Fixed Stress.Fixed.Construction.Mesh.Root Scaling.Equator.Window
open Quantize (Plan)
open Layer.Band (domain)
open Change (free)

namespace Sensor

variable {A : Type} [Fintype A] {c : Site} {L : ℕ} {V : Finset Site}
    {d e : ℝ} {P Q T : Sensor A c L}

theorem Close.triangle (hp : P.Close Q V d) (hq : Q.Close T V e) : P.Close T V (d+e) := by
  intro v hv i hi
  let μ := (free c L v).toMeasure
  have ha := (P.distance_test Q i).integrable μ
  have hb := (Q.distance_test T i).integrable μ
  refine (integral_mono ((P.distance_test T i).integrable μ) (ha.add hb) ?_).trans ?_
  · intro σ
    change P.distance T i σ ≤ P.distance Q i σ + Q.distance T i σ
    rw [distance,distance,distance,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun _ _ => abs_sub_le _ _ _
  rw [integral_add' ha hb]
  exact add_le_add (hp v hv i hi) (hq v hv i hi)

theorem Close.self (P : Sensor A c L) (V : Finset Site) (hd : 0 ≤ d) : P.Close P V d := by
  intro v _ i _
  simpa only [distance,sub_self,abs_zero,Finset.sum_const_zero,integral_zero] using hd

end Sensor

namespace Bump

open Piece (Row Heights)

theorem stable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η K ε : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hη : 0 < η) (hK : 0 < K)
    (hg : ∀ s, Charge.Regular (boxSum ν) (3/2 + η) K s)
    (hA : Ramp.Shell.Average ν) (hε : 0 < ε) :
    ∃ (q r : ℕ) (m : ℝ) (S : Finset (Heights q))
      (P : Plan ↥S (volume : Measure (Heights q))) (t : ℝ) (f : Row q r → RealTest) (d : ℝ),
      0 < q ∧ 0 < r ∧ 0 < m ∧ 0 < t ∧ Shape t f ∧ 0 < d ∧
      ∀ᶠ L : ℕ in atTop, ∀ (c : Site) (n : ℕ), 4 ≤ n →
      ∀ Q : Sensor (P.Alphabet (Row q r × Fin 2)) c L,
        Q.Close ((window ν c L f).sensor P (Piece.continuous_table q r m).measurable)
          (domain n) d → Q.Small n (domain n) ε := by
  obtain ⟨q,r,m,S,P,d,hq,hr,hm,hd,h⟩ := Piece.stable hν ht hη hK hg hA hε
  have hp := Piece.slope_pos q r hm
  obtain ⟨t,f,ht,hf,hb⟩ := approximation hν hq hr (div_pos (half_pos hd) hp)
  refine ⟨q,r,m,S,P,t,f,d/2,hq,hr,hm,ht,hf,half_pos hd,?_⟩
  filter_upwards [h,hb] with L hl hu
  intro c n hn Q hQ
  apply hl c n hn Q
  have hx := Piece.law_close (V := domain n) P hm (window ν c L f) (Piece.window ν c L q r)
    (δ := d / 2 / Piece.slope q r m) fun v _ i hi =>
      ⟨((Piece.continuous_read ν c L q r i).sub
        (continuous_read ν c L f i)).norm.integrable_of_hasCompactSupport (.of_compactSpace _),
        hu c v i hi⟩
  rw [mul_div_cancel₀ _ hp.ne'] at hx
  simpa only [add_halves] using hQ.triangle hx

end Bump
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter
