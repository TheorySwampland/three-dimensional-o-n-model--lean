module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Terminal.Extra

/-! On a fixed radial history the extra terminal factor changes only
the first angular table. Integrating the two layers gives its real total. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Terminal

open Finset MeasureTheory PhaseDiagram Four.Stream
open Leaf (Side)
open Five.Angular (Flow)
open scoped Classical

variable {N : ℕ+} {V E : Type} {m : ℕ} {s Δ B : ℝ}

open Large.Plane (tableWeight shifted)
open Likelihood (bump)

variable (G : Graph N V E) (t : E → ℝ) (i : Side E)

theorem endpoint (r : History N V E m) (θ : Frame V E m → Circle) :
    (Film.terminal G r true i : ℂ) *
      shifted (Chain.χ G.u G.v (.inl i)) (Chain.shift t i) (fun j => θ (true,j)) =
    Normal.dot (-Chain.shift t i) (Film.segment G r θ (i,true))
      (Film.source G (G.film r θ).1 (i,true)) := by
  have h : Polar.last ((G.film r θ).2 (i,true)) =
      (↑(Polar.last (r.2 (i,true))) : ℂ) *
        (↑(∏ j : Fin m, θ (true,.inr (i,j))) : ℂ) :=
    Polar.last_points (r.2 (i,true)) (fun j => θ (true,.inr (i,j)))
  rw [Film.terminal, Chain.terminal_dot, Film.segment, Film.source, Film.A_film, h]
  rfl

variable [Fintype E]

def table (Δ : ℝ) (r : History N V E m) :=
  tableWeight (Chain.χ G.u G.v)
    (Chain.strength (bump (Film.terminal G r true) i 1) (Film.rate Δ r true))
    (Chain.bias t)

theorem table_eq (Δ : ℝ) (r : History N V E m) (θ : Frame V E m → Circle) :
    table G t i Δ r (fun j => θ (true,j)) =
      Film.table G Δ r true t (fun j => θ (true,j)) *
        Window.extra G t i.1 (scale i.2) (G.film r θ) := by
  rw [table, bump_weight, endpoint, extra_one]
  rfl

variable [Fintype V]

def total (Δ : ℝ) (r : History N V E m) :=
  Chain.Z G.u G.v (bump (Film.terminal G r true) i 1) (Film.rate Δ r true) t

theorem factor (hΔ : 0 < Δ) (r : History N V E m) (θ : Frame V E m → Circle) :
    (G.pathDensity Δ (G.film r θ) : ℂ) * Window.weight G t i.1 (scale i.2) (G.film r θ) =
      (Film.radial G Δ r : ℂ) * table G t i Δ r (fun j => θ (true,j)) *
        Film.table G Δ r false 0 (fun j => θ (false,j)) := by
  rw [Window.weight, ← mul_assoc, Film.factor G hΔ, table_eq]
  ring

theorem integral (hΔ : 0 < Δ) {r : History N V E m} (hr : Supported r) :
    (∫ θ, (G.pathDensity Δ (G.film r θ) : ℂ) * Window.weight G t i.1 (scale i.2) (G.film r θ)
        ∂XY.product (Frame V E m)) =
      ((Film.radial G Δ r * total G t i Δ r * Film.total G Δ r false 0 : ℝ) : ℂ) := by
  have hk : 0 ≤ bump (Film.terminal G r true) i 1 :=
    Arrow.scale_nonneg (Film.terminal_nonneg G hr true) _ _
  have he : (∫ x, table G t i Δ r x ∂XY.product (Chain.Vertex V E m)) =
      (total G t i Δ r : ℂ) :=
    Chain.integral_tableWeight G.u G.v hk (Film.rate_nonneg hΔ hr true) t
  simp_rw [factor G t i hΔ, mul_assoc (Film.radial G Δ r : ℂ)]
  rw [integral_const_mul, Film.integral_layers, he, Film.integral_table G hΔ hr,
    Complex.ofReal_mul, Complex.ofReal_mul, mul_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Terminal
end
