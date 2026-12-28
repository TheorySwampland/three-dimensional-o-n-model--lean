module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Piece.Rule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.White.Trial

/-! One positive finite reporting table for all sufficiently large
odd tiles. The same margin of stability applies to every terminal
radius, every origin and every location. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Piece

open MeasureTheory Filter NonGaussian
open Stress.Fixed Stress.Fixed.Construction.Mesh.Root Scaling.Equator.Window
open Quantize (Plan)
open Layer.Band (domain)

theorem stable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η K ε : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hη : 0 < η) (hK : 0 < K)
    (hg : ∀ s, Charge.Regular (boxSum ν) (3/2 + η) K s)
    (hA : Ramp.Shell.Average ν) (hε : 0 < ε) :
    ∃ (q r : ℕ) (m : ℝ) (S : Finset (Heights q))
      (P : Plan ↥S (volume : Measure (Heights q))) (d : ℝ),
      0 < q ∧ 0 < r ∧ 0 < m ∧ 0 < d ∧
      ∀ᶠ L : ℕ in atTop, ∀ (c : Site) (n : ℕ), 4 ≤ n →
      ∀ Q : Sensor (P.Alphabet (Row q r × Fin 2)) c L,
        Q.Close ((window ν c L q r).sensor P (continuous_table q r m).measurable)
          (domain n) d → Q.Small n (domain n) ε := by
  have hp := Block.pinCost_pos
  obtain ⟨q,r,m,hq,hr,hm,h⟩ := Letter.White.trial hν ht hη hK hg hA
    (show 0 < ε / 2 / 2 / Block.pinCost by positivity)
  obtain ⟨S,P,d,hd,hp⟩ := finite hν q r m hε
  refine ⟨q,r,m,S,P,d,hq,hr,hm,hd,?_⟩
  filter_upwards [h] with L hL
  exact fun c n hn => hp c L n hn (fun v _ => hL c v)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Piece
