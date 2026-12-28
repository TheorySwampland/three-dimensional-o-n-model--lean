module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Tag.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Tag.Noise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Bump.Stable

/-! Choose the sine gain before the marks or the alphabet are
specified. A positive perturbation margin remains after adding
the marks and the background law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Tag

open MeasureTheory
open UniqueCFT.Report (Law)
open Change (free)

theorem reserve {ε : ℝ} (hε : 0 < ε) :
    ∃ (e : Gain) (d : ℝ), 0 < d ∧
      ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
        {c : Site} {L n : ℕ} {V : Finset Site} {P : Sensor A c L}
        {T Q : Sensor (A × Bits) c L} (b : Law A) (t : ℝ),
        P.Small n V (ε / 2) →
        (∀ σ i, ∃ u, T.read σ i = e.response b (P.read σ i) t u) →
        Q.Close T V d → Q.Small n V ε := by
  obtain ⟨δ,hδ,h⟩ := Sensor.stable hε
  let e : Gain := ⟨min 1 δ / 8,div_pos (lt_min one_pos hδ) (by norm_num),
    by linarith only [min_le_left (1:ℝ) δ]⟩
  have he : 4 * e.val ≤ δ/2 := by
    change 4 * (min 1 δ / 8) ≤ δ/2
    linarith only [min_le_right (1:ℝ) δ]
  refine ⟨e,δ/2,half_pos hδ,?_⟩
  intro A _ _ _ c L n V P T Q b t hp ht hq
  let F := P.pair (Sensor.noise (e.law 0 0) c L)
  have hf : T.Close F V (δ/2) := by
    intro v _ i _
    refine (integral_mono ((T.distance_test F i).integrable (free c L v).toMeasure)
      (integrable_const (δ/2)) ?_).trans_eq (by simp)
    intro σ
    obtain ⟨u,hu⟩ := ht σ i
    rw [Sensor.distance,hu]
    exact (e.response_near b _ _ u).trans he
  have hc := hq.triangle hf
  rw [add_halves] at hc
  exact h hc (hp.noise _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Tag
