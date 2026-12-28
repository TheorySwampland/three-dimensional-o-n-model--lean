module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Local
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Mask.Graph

/-! Apply the hitting comparison from the two rims in a graph
that was depleted before either entrance. All double labels lie
in the untouched region and can be rejoined twice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion

open MeasureTheory NonGaussian Bridge Bridge.Chain
open Scaling.Thermal.Length.Arrival
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (G : Bridge.Graph I E)
    {q : I → ℝ} {a b : I} {A D : I → Prop}

open Scaling.Record.Contact (Hitting Rim)

variable {J : Type} [Fintype J] {Y : J → I} {γ K : ℝ≥0∞}

omit [Fintype I] in
private theorem rim {j : I} {r : I → ℝ} (h : Entered G q D j r) : Rim G D j := by
  obtain ⟨i,hi,he⟩ := h.adjacent
  exact ⟨h.inside,i,hi,by rwa [Prediction.jump_symm]⟩

private theorem transfer (hq : 0 ≤ q) (ha : ¬ D a) (hA : ∀ i, A i → D i)
    (hY : ∀ u, D (Y u))
    (h : ∀ j r, Entered G q D j r → γ * visit G r j b A ≤
      K * ∑ u, ENNReal.ofReal (four G j b (Y u) (Y u) r)) :
    γ * visit G q a b A ≤ K * ∑ u, ENNReal.ofReal (four G a b (Y u) (Y u) q) := by
  let F (u : J) (j : I) (r : I → ℝ) := ENNReal.ofReal (four G j b (Y u) (Y u) r)
  have hf (u : J) (j : I) : Measurable (F u j) :=
    (four_continuous G _ _ _ _).measurable.ennreal_ofReal
  refine (Scaling.Thermal.Length.Arrival.compare G hq ha hA h).trans_eq ?_
  rw [enter_mul G K (F := fun j r => ∑ u, F u j r)
    (fun j => Finset.measurable_sum _ fun u _ => hf u j),enter_sum G Finset.univ hf]
  exact congrArg (K * ·) (Finset.sum_congr rfl fun u _ => four_rejoin G hq (hY u) (hY u))

theorem hitting (h : Hitting G D A Y γ K) (hA : ∀ i, A i → D i) (hY : ∀ u, D (Y u))
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hi : ∀ i, D i → q i = 1) (ha : ¬ D a) (hb : ¬ D b) :
    γ * visit G q a b A ≤ K * ∑ u, ENNReal.ofReal (four G a b (Y u) (Y u) q) := by
  refine transfer G hq ha hA hY fun j r hj => ?_
  rw [visit_swap]
  have hs : ∀ k s, Entered G r D k s → γ * visit G s k j A ≤
      K * ∑ u, ENNReal.ofReal (four G k j (Y u) (Y u) s) := by
    intro k s hk
    have ht : ∀ i, D i → s i = 1 := fun i hd =>
      (hk.intact i hd).trans ((hj.intact i hd).trans (hi i hd))
    refine (h s hk.nonnegative (hk.decrease.trans (hj.decrease.trans hq')) ht k j
      (rim G hk) (rim G hj)).trans ?_
    refine mul_le_mul_right (Finset.sum_le_sum fun u _ => ENNReal.ofReal_le_ofReal ?_) _
    rw [four,Sector.residual_pair G hk.nonnegative]
    exact half_le_self (pairResponse_nonneg G hk.nonnegative _ _ _)
  refine (transfer G hj.nonnegative hb hA hY hs).trans_eq ?_
  exact congrArg (K * ·) (Finset.sum_congr rfl fun u _ => by
    rw [four,four,add_comm (Pi.single j 1)])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion
end
