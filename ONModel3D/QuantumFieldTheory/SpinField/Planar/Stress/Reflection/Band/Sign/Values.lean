module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Sign.Swap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Sign.Pin

/-! # Joint estimates after both endpoint identifications -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Sign

open Critical.AxialComparison Construction Construction.WallGate
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open StatisticalMechanics StatisticalMechanics.PhaseDiagram Filter MeasureTheory NonGaussian
open scoped Topology unitInterval

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {S T : Finset V} {a b : V} {x y X Y : E → V}

def offered (S T : Finset V) (x y X Y : E → V) (K : E → ℝ)
    (a b : V) (f : Bool → Bool → ℝ) (u : V → I) :=
  ∑ w, ∑ z, f (w a) (w b) * (signWeight (collapse S T a b ∘ x) (collapse S T a b ∘ y)
    K (raised (S ∪ T) u) w * signWeight X Y (eraseEnds (S ∪ T) x y K)
    (raised (S ∪ T) (otherBlock u)) z)

theorem offered_one (S T : Finset V) (x y X Y : E → V) (K : E → ℝ)
    (a b : V) (u : V → I) :
    offered S T x y X Y K a b (fun _ _ => 1) u =
      density (S ∪ T) (collapse S T a b ∘ x) (collapse S T a b ∘ y)
        X Y K (eraseEnds (S ∪ T) x y K) u := by
  simp only [offered, one_mul, ← Finset.sum_mul_sum, sum_signWeight, density]

theorem offered_pair (ha : a ∈ S) (hb : b ∈ T)
    (x y X Y : E → V) (K : E → ℝ) (u : V → I) :
    offered S T x y X Y K a b (fun l r => sign l * sign r) u =
      density (S ∪ T) (collapse S T a b ∘ x) (collapse S T a b ∘ y)
        X Y K (eraseEnds (S ∪ T) x y K) u *
      signReading (collapse S T a b ∘ x) (collapse S T a b ∘ y)
        K ![a, b] (raised (S ∪ T) u) := by
  have hr := sum_signReading (collapse S T a b ∘ x) (collapse S T a b ∘ y)
    K ![a,b] (raised (S ∪ T) u)
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    raised_sign (Finset.mem_union_left T ha), raised_sign (Finset.mem_union_right S hb)] at hr
  simp only [offered, ← mul_assoc, ← Finset.sum_mul_sum, sum_signWeight, hr, density]
  ring

theorem four_offered (hd : Disjoint S T) (ha : a ∈ S) (hb : b ∈ T)
    (hx : ∀ e, x e ∉ S ∪ T → X e = x e) (hy : ∀ e, y e ∉ S ∪ T → Y e = y e)
    (K : E → ℝ) (f : Bool → Bool → ℝ) :
    4 * mean (offered S T x y X Y K a b f) =
      ∑ l, ∑ r, f l r * (signCount V * Z S T x y K l r) := by
  have h (u) : 4 * offered S T x y X Y K a b f u =
      ∑ l, ∑ r, f l r * sectionWeight S T x y K l r u := by
    simpa only [offered, sectionWeight, Finset.mul_sum] using two_signs hd ha hb hx hy K f u
  have hi (l r) : Integrable (fun u => f l r * sectionWeight S T x y K l r u)
      (Measure.pi fun _ => amplitudePrior) :=
    ((continuous_sectionWeight S T x y K l r).integrable_of_hasCompactSupport
      (.of_compactSpace _)).const_mul _
  rw [mean, ← integral_const_mul]
  simp only [h]
  rw [integral_finsetSum _ (fun l _ => integrable_finsetSum _ fun r _ => hi l r)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_finsetSum _ (fun r _ => hi l r)]
  exact Finset.sum_congr rfl fun r _ => by
    rw [integral_const_mul, ← sectionWeight_mean]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Sign
end
