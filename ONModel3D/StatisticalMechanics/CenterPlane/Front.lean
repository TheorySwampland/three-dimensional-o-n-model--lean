module

public import ONModel3D.StatisticalMechanics.CenterPlane.Geometry
public import ONModel3D.StatisticalMechanics.CenterPlane.Probe
public import ONModel3D.StatisticalMechanics.CenterPlane.Turn

/-! Upper normal-bond weights for a finite plane change as in
center-plane/short.md, lines 46–50. Spin rotations are deterministic. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

open Filter MeasureTheory
open scoped Topology InnerProductSpace

open PhaseDiagram

variable {N : ℕ+} {β : ℝ} {k l : Fin 3} {D : Finset Site} {x : Site}
  {μ ν : ProbabilityMeasure (SpinConfiguration N)}

def normalWeight (β : ℝ) (k : Fin 3) (x : Site) (u : Rot N) : C(SpinConfiguration N,ℝ) :=
  ⟨fun σ => Real.exp (β * ⟪(rotateSpin u (σ x)).val - (σ x).val,
    (σ (x + Pi.single k 1)).val⟫_ℝ), by
    have hc : Continuous fun σ : SpinConfiguration N => (rotateSpin u (σ x)).val :=
      continuous_subtypeVal.comp ((rotateSpin u).continuous.comp (continuous_apply x))
    exact (continuous_const.mul ((hc.sub (continuous_subtypeVal.comp (continuous_apply x))).inner
      (continuous_subtypeVal.comp (continuous_apply _)))).rexp⟩

theorem normalWeight_apply (β : ℝ) (k : Fin 3) (x : Site) (u : Rot N) (σ : SpinConfiguration N) :
    normalWeight β k x u σ = Real.exp (β * ⟪(rotateSpin u (σ x)).val - (σ x).val,
      (σ (x + Pi.single k 1)).val⟫_ℝ) := rfl

theorem normalWeight_pos (β : ℝ) (k : Fin 3) (x : Site) (u : Rot N) (σ : SpinConfiguration N) :
    0 < normalWeight β k x u σ := Real.exp_pos _

def front (β : ℝ) (k : Fin 3) (D : Finset Site) (g : Site → Rot N) : C(SpinConfiguration N,ℝ) :=
  ∏ y ∈ D, normalWeight β k y (g y)

theorem front_apply (β : ℝ) (k : Fin 3) (D : Finset Site) (g : Site → Rot N)
    (σ : SpinConfiguration N) : front β k D g σ = ∏ y ∈ D, normalWeight β k y (g y) σ := by
  simp [front]

theorem front_exp (β : ℝ) (k : Fin 3) (D : Finset Site) (g : Site → Rot N)
    (σ : SpinConfiguration N) :
    front β k D g σ = Real.exp (β * ∑ y ∈ D, ⟪(rotateSpin (g y) (σ y)).val - (σ y).val,
      (σ (y + Pi.single k 1)).val⟫_ℝ) := by
  rw [front_apply,Finset.mul_sum,Real.exp_sum]
  rfl

theorem front_pos (β : ℝ) (k : Fin 3) (D : Finset Site) (g : Site → Rot N)
    (σ : SpinConfiguration N) : 0 < front β k D g σ := by
  rw [front_exp]
  exact Real.exp_pos _

theorem front_singleton (β : ℝ) (k : Fin 3) (x : Site) (g : Site → Rot N) :
    front β k {x} g = normalWeight β k x (g x) := by simp [front]

theorem front_insert (β : ℝ) (k : Fin 3) (hx : x ∉ D) (g : Site → Rot N) :
    front β k (insert x D) g = normalWeight β k x (g x) * front β k D g :=
  Finset.prod_insert hx

theorem depends_front (β : ℝ) (k : Fin 3) (g : Site → Rot N)
    {A : Set Site} (he : ∀ y ∈ D, y ∈ A ∧ y + Pi.single k 1 ∈ A) :
    DependsOn (⇑(front β k D g)) A := by
  intro σ τ h
  rw [front_apply,front_apply]
  refine Finset.prod_congr rfl fun y hy => ?_
  rw [normalWeight_apply,normalWeight_apply,h _ (he y hy).1,h _ (he y hy).2]

theorem depends_front_half (β : ℝ) (hD : (D : Set Site) ⊆ plane k) (g : Site → Rot N) :
    DependsOn (⇑(front β k D g)) {z : Site | 0 ≤ z k} := by
  apply depends_front β k g
  intro y hy
  have hz : y k = 0 := hD hy
  simp [hz]

end QFTModel.ONModel3D.StatisticalMechanics.CenterPlane
end
