module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Film.Integral

/-! For a supported radial history the rate and terminal strengths
read back exactly. The complex shift then integrates to the real ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Film

open Finset MeasureTheory PhaseDiagram Four.Stream
open LayerBridge.Capacity (exchange)
open Leaf (Side corner)
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ : ℝ}

variable (G : Graph N V E) {r : History N V E m}

theorem amp_film (hr : Supported r) (θ : Frame V E m → Circle) (p : Bool) (i : Side E) :
    G.amp (G.film r θ).1 p i = amplitude G r (i,p) := by
  rw [Graph.amp, Graph.drift, norm_mul, norm_A_film, Complex.norm_conj,
    norm_center_film, abs_of_pos (hr.1 _)]
  rfl

theorem norm_path_film (hr : Supported r) (θ : Frame V E m → Circle) (i : Branch E) :
    (fun j => ‖(G.film r θ).2 i j‖) = r.2 i :=
  funext (Polar.norm_points_of_nonneg (T := r.2 i) (fun j => (hr.2 i j).le)
    (fun j => θ (i.2,.inr (i.1,j))))

theorem k_film (hr : Supported r) (θ : Frame V E m → Circle) (p : Bool) :
    G.k (G.film r θ) p = terminal G r p := by
  funext i
  rw [Graph.k, amp_film G hr, norm_path_film G hr]
  rfl

theorem innerRate_film (Δ : ℝ) (hr : Supported r) (θ : Frame V E m → Circle) (p : Bool) :
    innerRate Δ (G.film r θ) p = rate Δ r p := by
  funext a
  rw [innerRate, norm_path_film G hr]
  rfl

variable [Fintype V] [Fintype E]

theorem ratio_film (Δ : ℝ) (hr : Supported r) (θ : Frame V E m → Circle) (t : E → ℝ) :
    G.ratio Δ t (G.film r θ) = total G Δ r true t / total G Δ r true 0 := by
  rw [Graph.ratio, k_film G hr, innerRate_film G Δ hr]
  rfl

theorem integral_ratio (hΔ : 0 < Δ) {r : History N V E m} (hr : Supported r) (t : E → ℝ) :
    (∫ θ, (G.pathDensity Δ (G.film r θ) : ℂ) * G.boost t (G.film r θ) ∂XY.product (Frame V E m)) =
      ∫ θ, ((G.pathDensity Δ (G.film r θ) * G.ratio Δ t (G.film r θ) : ℝ) : ℂ)
        ∂XY.product (Frame V E m) := by
  rw [integral G hΔ hr, integral_complex_ofReal]
  simp_rw [ratio_film G Δ hr]
  rw [integral_mul_const, integral_zero G hΔ hr, Complex.ofReal_inj]
  have hp := total_pos G hΔ hr true 0
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Film
end
