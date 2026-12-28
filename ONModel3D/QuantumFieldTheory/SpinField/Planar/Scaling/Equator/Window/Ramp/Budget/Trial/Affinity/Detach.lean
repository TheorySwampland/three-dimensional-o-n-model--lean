module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Joined

/-! # Using independent arrays of signs at the two ends -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist
open Stress.Fixed.Gap.Arm.Uncolored

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable {S T : Finset V} {x y : E → V} {J : E → ℝ} {L : ℝ} {f g : V → V}
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin

variable {i j u v : V} {a b : V → Circle}

open Critical.AxialComparison
variable {P Q : Chart V} {l k : V → ℕ}

theorem joint_congr (S T : Finset V) (W : (V → Circle) → ℝ)
    {a' b' : V → Circle} (ha : ∀ i ∈ S, a i = a' i) (hb : ∀ i ∈ T, b i = b' i) :
    joint S T W a b = joint S T W a' b' := by
  refine integral_congr_ae (.of_forall fun z => congrArg W ?_)
  funext i
  by_cases hs : i ∈ S
  · simp [fixAngles,hs,ha i hs]
  by_cases ht : i ∈ T
  · simp [fixAngles,hs,ht,hb i ht]
  simp [fixAngles,hs,ht]

omit [Fintype V] [DecidableEq V] in
theorem Chart.supported.congr (hp : P.supported S)
    {r r' s s' : V → Bool} (hr : ∀ i ∈ S, r i = r' i) (hs : ∀ i ∈ S, s i = s' i)
    (i : V) (hi : i ∈ S) : P.table r s i = P.table r' s' i := by
  apply Circle.ext
  apply Complex.ext
  · change (XY.re ∘ P.table r s) i = (XY.re ∘ P.table r' s') i
    rw [P.real,P.real,labels,labels,hr _ (hp.1 i hi)]
  change (XY.im ∘ P.table r s) i = (XY.im ∘ P.table r' s') i
  rw [P.imag,P.imag,labels,labels,hs _ (hp.2 i hi)]

theorem split_signs (S : Finset V) (F : (V → Bool) → (V → Bool) → ℝ) :
    signCount V * (∑ r, ∑ s, F r s) =
      ∑ r, ∑ s, ∑ p, ∑ q, F (merge S r p) (merge S s q) := by
  symm
  calc
    _ = ∑ r, ∑ p, ∑ s, ∑ q, F (merge S r p) (merge S s q) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      have hm (r : V → Bool) := merge_sum S (F r)
      simp_rw [hm,← Finset.mul_sum]
      rw [merge_sum S (fun r => ∑ s, F r s),signCount,sq,
        mul_assoc]

theorem marked_split (x y : E → V) (J : E → ℝ) (hd : Disjoint S T)
    (hp : P.supported S) (hq : Q.supported T)
    (hl : OnPins (S ∪ T) l) (hk : OnPins (S ∪ T) k) :
    signCount V * marked S T x y J P Q l k =
      ∑ r, ∑ s, ∑ p, ∑ q, monomial l (merge S r p) * monomial k (merge S s q) *
        joint S T (graphWeight x y J) (P.table r s) (Q.table p q) := by
  rw [marked_eq x y J hp hq hl hk,split_signs S]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      congrArg (_ * ·) (joint_congr S T _ ?_ ?_)
  · exact hp.congr (fun i hi => ite_eq_left hi) (fun i hi => ite_eq_left hi)
  exact hq.congr (fun i hi => ite_eq_right (Finset.disjoint_left.mp hd.symm hi))
    (fun i hi => ite_eq_right (Finset.disjoint_left.mp hd.symm hi))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity
end
