module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transfer.Replace
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Rotation.Spin
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Resample.Law
import Mathlib.Tactic.Linarith

/-! At a quarter turn the first planar squared radius becomes the
second one. Only the endpoints of marked edges can change this
table in the replacement step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Return

open MeasureTheory Four.Stream
open Moderate (planar)
open Moderate.Exchange (planar_nonneg planar_le_one continuous_planar)
open Large.Plane (place Visible place_other radius_sq radius_place)
open Five.Exchange (Cost)

variable {N : ℕ+} {V E : Type} {m : ℕ} {D : ℝ} (G : Graph N V E)

def table (σ : V → Spin N) (i : V) := planar G.c G.d (σ i)

theorem continuous_table : Continuous (table G) := continuous_pi fun _ => continuous_planar _

theorem mem_table (σ : V → Spin N) : table G σ ∈ Set.Icc (0 : V → ℝ) 1 :=
  ⟨fun _ => planar_nonneg _, fun _ => planar_le_one G.axes.cd _⟩

theorem first (σ : V → Spin N) (φ : V → Circle) :
    table G (place G.axes.ab σ φ) = table G σ := by
  funext i
  rw [table,planar,place_other G.axes.ab σ φ i G.c G.axes.ac.symm G.axes.bc.symm,
    place_other G.axes.ab σ φ i G.d G.axes.ad.symm G.axes.bd.symm]
  rfl

theorem second (σ : V → Spin N) (φ : V → Circle) :
    table G (place G.axes.cd σ φ) = table G σ := by
  funext i
  rw [table,table,planar,planar,← radius_sq G.axes.cd,← radius_sq G.axes.cd, radius_place]

theorem table_rotated (σ : V → Spin N) :
    (fun i => planar G.a G.b (Rotation.swing G (Real.pi/2) σ i)) = table G σ := by
  funext i
  simp only [table, planar, Rotation.swing_a, Rotation.swing_b, Real.cos_pi_div_two,
    Real.sin_pi_div_two, zero_mul, one_mul, zero_sub, neg_sq]

variable [Fintype V] [Fintype E]

theorem rotated (u : E → ℝ) (ω : World N V E m) :
    Real.log (Tilted.original G u (Rotation.world G (Real.pi/2) ω).1.1) =
      Moderate.Exchange.tableGain G.u G.v (fun _ => G.β) u (table G ω.1.1) := by
  rw [Tilted.original, Moderate.Exchange.localRatio_eq G.axes.ab,
    Rotation.world, Rotation.turn, Moderate.Exchange.tableGain]
  exact congrArg (fun w => Real.log (Moderate.Exchange.tableRatio G.u G.v
    (fun _ => G.β) u w)) (table_rotated G ω.1.1)

variable [DecidableEq V]

def price (v : E → ℝ) (A : Cost N D) (l : ℕ) (t : ℝ) (σ : V → Spin N) :=
  A.replacement G.u G.v (fun _ => G.β) v l t (table G σ)

theorem continuous_price (v : E → ℝ) (A : Cost N D) (l : ℕ) (t : ℝ) :
    Continuous (price G v A l t) :=
  (Moderate.Exchange.continuous_price (fun _ => G.pos.le) _ _ _ _ _).comp (continuous_table G)

theorem visible_first (v : E → ℝ) (A : Cost N D) (l : ℕ) (t : ℝ) :
    Visible G.axes.ab (price G v A l t) := by
  intro σ φ
  rw [price, price, first]

theorem visible_second (v : E → ℝ) (A : Cost N D) (l : ℕ) (t : ℝ) :
    Visible G.axes.cd (price G v A l t) := by
  intro σ φ
  rw [price, price, second]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Return
end
