module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive.Pair

/-! A finite exterior word paired with a scaled magnetic doublet. The
joint translation is transferred to the exterior word before the
radius tends to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter Stress.Geometry Matrix
open scoped Topology RealInnerProductSpace

open MeasureTheory Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Insertion.Radial (Space Good Word state vector pairing inner_vector)

variable {K : Kernel 2} {Δ B h : ℝ} {μ : FieldLaw 2}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}


variable {n : ℕ} {y : Config 2 n} {l : Fin n → Fin 2} {a p q : Point 2} {r : ℝ}

/-- Normalize the common-color sum by the dimensions of its two
magnetic legs. Only a finite magnetic kernel is evaluated. -/
def doublet (K : Kernel 2) (Δ : ℝ) (l : Fin n → Fin 2) (y : Config 2 n)
    (p q : Point 2) (h : ℝ) : ℝ :=
  ∑ i : Fin 2, h ^ (2 * Δ) *
    K (2 + n) (Fin.append ![i,i] l) (Fin.append ![h • p, h • q] y)

theorem translated_endpoints {u : Direction} (hp : p - a = r • u.val)
    (hq : q - a = -(r • u.val)) (h : ℝ) (y : Config 2 n) :
    translate (Fin.append ![h • p, h • q] y) a h =
      Fin.append (endpoints (h * r) u.val) (translate y a h) := by
  funext i
  cases i using Fin.addCases with
  | right j => simp [translate]
  | left j =>
    fin_cases j <;> simp [translate, endpoints, ← smul_sub, hp, hq, smul_neg, smul_smul]

theorem diameter_external {s : ℝ} (hs : 0 < s) (hs' : s < 1) (u : Direction)
    (hy : Function.Injective y) (ho : ∀ i, 1 < radius (y i)) :
    Function.Injective (Fin.append (endpoints s u.val) y) := by
  let hd := diameter hs hs' u 0
  exact Fin.append_injective_iff.mpr ⟨hd.distinct, hy,
    fun i j e => (lt_trans (hd.inside i) (ho j)).ne (congrArg radius e)⟩

theorem doublet_shift (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (l : Fin n → Fin 2) (hy : Function.Injective y)
    (ho : ∀ i, 1 < radius (translate y a h i)) (hh : 0 < h) (hr : 0 < r)
    (h1 : h * r < 1) {u : Direction}
    (hp : p - a = r • u.val) (hq : q - a = -(r • u.val)) :
    doublet K Δ l y p q h = (r ^ (2 * Δ))⁻¹ *
      ⟪shellState (magneticExtension K) Δ (h * r) u.val, outside K Δ l (translate y a h)⟫ := by
  have hs := mul_pos hh hr
  have hd := diameter_external hs h1 u (translate_injective hy a h) ho
  have he := translated_endpoints hp hq h y
  have hin : Function.Injective (Fin.append ![h • p, h • q] y) := by
    rw [← he] at hd
    exact fun i j h' => hd (congrArg (fun x => x - h • a) h')
  rw [doublet, shellState, sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [← magnetic_translate hc (Fin.append ![i,i] l) hin a h, he, real_inner_smul_left, state,
    dite_eq_left (endpoints_good hs h1 u.val u.property),
    outside_pair hc l (translate_injective hy a h) ho, Real.mul_rpow hh.le hr.le]
  rw [mul_assoc (h ^ (2 * Δ)), mul_left_comm _ (h ^ (2 * Δ)),
    inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hr _).ne']
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive
end
