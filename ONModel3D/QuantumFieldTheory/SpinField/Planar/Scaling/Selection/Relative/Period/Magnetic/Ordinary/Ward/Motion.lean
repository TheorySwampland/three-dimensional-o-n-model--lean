module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Ordinary.Ward.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Ordinary.Dense
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Real.Motion

/-! Mixed moments at fixed radius are continuous under translation
of all their centers. No uniform bound as the radius shrinks is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Ordinary.Ward

open Critical Reference Filter MeasureTheory Finset
open Letter.Packet.Field Letter.Packet.Field.Plane
open Letter.Packet.Field.Low (Setup)
open Equator.Rigid (normalizedLaw normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open QFTInfra.Foundation (Point)
open Selection.Return.Local
open Response (UniformMoment fieldIntegral field_pair replace_limit)
open scoped Classical Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} {q : ℕ}

local notation "μ" => ProbabilityMeasure.toMeasure (normalizedLaw Q)

theorem insertion_tendsto (u : Radial.System Q Δ) (h : Vertex.Joint Q) {R : Spacing}
    (d : ℝ) (z : space Q Δ) {y : ℕ → Point 2} {x : Point 2}
    (hy : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun n => insertion u h d z (y n) R) atTop (𝓝 (insertion u h d z x R)) := by
  have he (p) : insertion u h d z p R =
      ((R.val^d)⁻¹ * R.val^3) • Vertex.insertion u h z p R := by
    rw [insertion,Vertex.insertion,smul_smul,mul_assoc,mul_inv_cancel₀ (pow_ne_zero 3 R.property.ne'),mul_one]
  simp_rw [he]
  exact (Response.insertion_tendsto u h (R := R) z hy).const_smul _

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {m r : ℕ} {v : Model Q Δ m A} {s : Setup v r} {P : Fin q → Smooth.Label s}
    (h : Vertex.Joint Q)

local notation "u" => v.system

theorem moment_tendsto {z : Fin q → space Q Δ} (hz : ∀ i, Scalar (P i) (z i))
    {y : ℕ → Fin q → Point 2} {x : Fin q → Point 2}
    (hy : ∀ i, Tendsto (fun n => y n i) atTop (𝓝 (x i))) (R : Spacing) :
    Tendsto (fun n => moment u h (fun i => (P i).energy) z (y n) R) atTop (𝓝 (moment u h (fun i => (P i).energy) z x R)) := by
  let U (i : Fin q) (_ : ℕ) := insertion u h (P i).energy (z i) (x i) R
  let V (i : Fin q) (n : ℕ) := insertion u h (P i).energy (z i) (y n i) R
  let L (F : Fin q → ℕ → Radial.Ambient Q) (n : ℕ) := fieldIntegral (fun i => F i n)
  refine replace_limit L U V tendsto_const_nhds fun J i hi => ?_
  let F := J.piecewise V U
  let W := (insert i J).piecewise V U
  have hm (j) : UniformMoment Q (fun n => ⇑(F j n)) := by
    by_cases hj : j ∈ J
    · rw [show F j = V j from piecewise_eq_of_mem J V U hj]
      exact uniform_insertion u h (hz j).eigen (hz j).low (hz j).nonneg (fun n => y n j) (R := R) (r := fun _ => R) (fun _ => le_rfl)
    rw [show F j = U j from piecewise_eq_of_notMem J V U hj]
    exact uniform_insertion u h (hz j).eigen (hz j).low (hz j).nonneg (fun _ => x j) (R := R) (r := fun _ => R) (fun _ => le_rfl)
  obtain ⟨C,Y,hY⟩ := (UniformMoment.product (univ.erase i)
    (fun j n => ⇑(F j n)) (fun j _ => hm j)).ambient
  have ht := Response.pair_limit (H := Y) (insertion_tendsto u h (R := R) (P i).energy (z i) (hy i)) (fun n => (hY n).2)
  refine ht.congr fun n => ?_
  have hW : ⇑(Y n) =ᵐ[μ] (fun ω => ∏ j ∈ univ.erase i, W j n ω) := by
    refine (hY n).1.trans (.of_forall fun ω => prod_congr rfl fun j hj => ?_)
    rw [show W j = F j from piecewise_insert_of_ne J V U (mem_erase.mp hj).1]
  change _ = fieldIntegral (fun j => F j n) - fieldIntegral (fun j => W j n)
  rw [field_pair _ i (Y n) (hY n).1,field_pair _ i (Y n) hW,
    show F i = U i from piecewise_eq_of_notMem _ _ _ hi,show W i = V i from piecewise_insert_self ..]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Ordinary.Ward
end
