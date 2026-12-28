module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Bump.Sample

/-! Interface with an actual reader of finitely many real magnetic
windows. The same response function is used for every microscopic
side length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Bump

open MeasureTheory NonGaussian Critical Scaling
open Piece (Row Vector Heights)
open Quantize (Plan)
open UniqueCFT.Report (Law)

variable {q r : ℕ} {m t : ℝ} {f : Row q r → RealTest}
    {S : LatticeFamily} {H : Type} [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H]
    (P : Plan H (volume : Measure (Heights q)))

def channel (r : ℕ) (m : ℝ) (u : Vector q r) : Law (P.Alphabet (Row q r × Fin 2)) :=
  Piece.rule P r m (factor (radius q r) • u)

theorem channel_continuous (r : ℕ) (hm : 0 < m) (w : P.Alphabet (Row q r × Fin 2)) :
    Continuous fun u => (channel P r m u).mass w :=
  (Piece.rule_continuous P hm w).comp (continuous_const_smul _)

theorem Shape.zero (hf : Shape t f) (hq : 0 < q) (hr : 0 < r) (j : Row q r)
    (x : Piece.Position) (hx : 1/2 < ‖x‖) : f j x = 0 := by
  by_contra he
  have hu := Metric.mem_ball.mp (hf.strict hq hr j (subset_tsupport _ he))
  rw [dist_zero_right] at hu
  exact hx.not_ge hu.le

theorem channel_read (ν : ProbabilityMeasure (SpinConfiguration 2)) (hS : IsRawField S)
    (hf : Shape t f) (hq : 0 < q) (hr : 0 < r) (m : ℝ) (L : ℕ)
    (σ : SpinConfiguration 2) (i : Site) :
    channel P r m (fun k => scale ν L *
        S (mesh L) σ (translate i (componentTest (N := 2) k.2 (f k.1)))) =
      ((window ν 0 L f).sensor P (Piece.continuous_table q r m).measurable).read σ i := by
  exact congrArg (Piece.rule P r m) (sample ν hS hf hq hr L i σ)

theorem sensor_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) (hS : IsRawField S)
    (hf : Shape t f) (hq : 0 < q) (hr : 0 < r) (m : ℝ) (L : ℕ)
    {Q : Sensor (P.Alphabet (Row q r × Fin 2)) 0 L}
    (hQ : ∀ σ i, Q.read σ i = channel P r m (fun k => scale ν L *
        S (mesh L) σ (translate i (componentTest (N := 2) k.2 (f k.1))))) :
    Q = (window ν 0 L f).sensor P (Piece.continuous_table q r m).measurable := by
  have he : Q.read = ((window ν 0 L f).sensor P (Piece.continuous_table q r m).measurable).read :=
    funext fun σ => funext fun i => (hQ σ i).trans (channel_read P ν hS hf hq hr m L σ i)
  cases Q
  congr 1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Bump
end
