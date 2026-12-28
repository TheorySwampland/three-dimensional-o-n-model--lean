module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Insert.Return

/-! Compute both angular limits on the actual insertion matrix.
Its two vacuum coefficients determine every other product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Insert

open Critical
open Critical.Interaction hiding radius
open Filter MeasureTheory Stress
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Insertion.Radial hiding step
open Stress.Fusion.Odd
open Stress.Geometry
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ t : ℝ} {x y : Magnetic K Δ} {i j k : Fin 3}

open Neutral.Angular (step step_limit)

variable {E : Type} {p : ℝ}

open Neutral (MatrixElement ground derivative)
open Neutral.Angular (exponent)


variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℝ}
    (J : E →ₗᵢ[ℝ] Magnetic K Δ)

variable [FiniteDimensional ℝ E]

theorem factor (h : Geometry K Δ) {a b : Option E → ℝ}
    (ha : ∀ u, a u * a none = ground (Neutral.Dipole.source J) u ∧
      4 * (b u * b none) = derivative (Neutral.Dipole.source J) Δ d u)
    (hm : ∀ v w,
      Tendsto (fun k => evenForm i (front J d i) k v w) atTop (𝓝 (a v * a w)) ∧
      Tendsto (fun k => oddForm i (front J d i) k v w) atTop (𝓝 (b v * b w)))
    (v w : Option E) (hw : fixed J i w) :
    let s := Neutral.Dipole.source J
    Tendsto (fun n => Neutral.even (matrix J d i n true) (matrix J d i n false)
      (Real.exp (n*Δ)) v w) atTop (𝓝 (ground s v * ground s w)) ∧
    Tendsto (fun n => Neutral.odd (matrix J d i n true) (matrix J d i n false)
      (2*Δ * Real.exp (n*(Δ+1))) v w) atTop
      (𝓝 (derivative s Δ d v * derivative s Δ d w)) := by
  intro s
  have hp : a none * a none = 1 := (ha none).1
  have hq : 4 * (b none * b none) = 2*Δ := (ha none).2
  have he : ground s v * ground s w = a v * a w := by
    unfold s
    rw [← (ha v).1,← (ha w).1]
    calc
      _ = a v * a w * (a none * a none) := by ring
      _ = _ := by rw [hp,mul_one]
  have hd : derivative s Δ d v * derivative s Δ d w = 2*Δ * (4 * (b v * b w)) := by
    unfold s
    rw [← (ha v).2,← (ha w).2,← hq]
    ring
  have hg := polarities (d := d) J h v w hw
  rw [he,hd]
  exact ⟨(hm v w).1.congr' (hg.mono fun _ h' => h'.1.symm),
    (((hm v w).2.const_mul 4).const_mul (2*Δ)).congr' (hg.mono fun _ h' => h'.2.symm)⟩

theorem limits (h : Geometry K Δ) (h₀ : 0 < Δ) (hΔ : Δ < 1)
    (hs : realSpan K Δ ≤ sector Δ (Magnet.state K Δ 0))
    (hf : FiniteDimensional ℝ (Band (magneticExtension K) Δ (Δ+1)))
    (hy : ∀ v, front J d i v ∈ realSpan K Δ) (hz : ∀ v, Balanced (pair i).2 (front J d i v))
    (hu : ∀ (v : Option E) (b : Bool) (t : ℝ), 0 < t → t < 1/4 →
      ⟪front J d i v,normalized (magneticExtension K) Δ Δ t
        (pole K Δ (signed b (site (pair i).1)))⟫_ℝ =
      Neutral.Angular.response (ground (Neutral.Dipole.source J) v) (exponent Δ d v)
        (signed b (Buffer.shrink*t)))
    (v w : Option E) (hw : fixed J i w) :
    let s := Neutral.Dipole.source J
    Tendsto (fun n => Neutral.even (matrix J d i n true) (matrix J d i n false)
      (Real.exp (n*Δ)) v w) atTop (𝓝 (ground s v * ground s w)) ∧
    Tendsto (fun n => Neutral.odd (matrix J d i n true) (matrix J d i n false)
      (2*Δ * Real.exp (n*(Δ+1))) v w) atTop
      (𝓝 (derivative s Δ d v * derivative s Δ d w)) := by
  obtain ⟨a,b,hm⟩ := modes h h₀ hΔ hs hf (front J d i) hy hz
  exact factor J h (fun u => anchor J h i u (hu u) (hm u none).1 (hm u none).2) hm v w hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Insert
end
