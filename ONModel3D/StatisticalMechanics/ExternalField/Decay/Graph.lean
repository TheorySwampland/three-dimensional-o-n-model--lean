module

public import ONModel3D.StatisticalMechanics.ExternalField.Model
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Slope
public import ONModel3D.StatisticalMechanics.LeeYang.Interaction

/-! Finite ferromagnetic graphs with site fields and one-coordinate penalties.
A free region of the lattice is the graph of its internal bonds, since the
crossing bonds carry the zero vector outside. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Decay

open MeasureTheory LeeYang
open LayerBridge.Capacity (exchange continuous_exchange)
open scoped InnerProductSpace

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a : Fin N}

/-- Bond energy with linear and quadratic one-site terms. -/
def graphAction (u v : E → I) (J : E → ℝ) (w A : I → Fin N → ℝ) (σ : I → Spin N) : ℝ :=
  exchange u v J σ + ∑ i, ∑ j, (w i j * (σ i).val j - A i j * ((σ i).val j)^2)

omit [Fintype I] in
theorem continuous_coord (i : I) (j : Fin N) : Continuous fun σ : I → Spin N => (σ i).val j :=
  (EuclideanSpace.proj j).continuous.comp (continuous_subtypeVal.comp (continuous_apply i))

omit [Fintype I] in
theorem abs_coord_le (i : I) (j : Fin N) (σ : I → Spin N) : |(σ i).val j| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le _ _).trans_eq (norm_eq_of_mem_sphere (σ i))

theorem continuous_graphAction (u v : E → I) (J : E → ℝ) (w A : I → Fin N → ℝ) :
    Continuous (graphAction u v J w A) :=
  (continuous_exchange u v J N).add (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => (continuous_const.mul (continuous_coord i j)).sub
      (continuous_const.mul ((continuous_coord i j).pow 2)))

/-- The comparison of components applies when neither term sees `a`. -/
theorem admits_graphAction (u v : E → I) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e)
    {w A : I → Fin N → ℝ} (hw : ∀ i, w i a = 0) (hA : ∀ i j, 0 ≤ A i j)
    (ha : ∀ i, A i a = 0) : Admits a (graphAction u v J w A) := by
  have h := ((admits_field a w).edges Finset.univ u v (J := J) (fun e _ => hJ e)).pins hA ha
  convert h using 1
  funext σ
  have hs (i : I) : ∑ j, w i j * (σ i).val j =
      ∑ j ∈ Finset.univ.erase a, w i j * (σ i).val j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), hw, zero_mul, zero_add]
  simp only [graphAction, exchange, linearField, bias, Finset.sum_sub_distrib, hs]
  ring

/-- The two endpoints of a positively oriented bond. -/
def target (b : Site × Fin 3) : Site := b.1 + Pi.single b.2 1

/-- Bonds with both endpoints in the region. -/
abbrev Internal (Λ : Finset Site) : Type :=
  ↥((incidentBonds Λ).filter fun b => b.1 ∈ Λ ∧ target b ∈ Λ)

def tail {Λ : Finset Site} (b : Internal Λ) : ↥Λ := ⟨b.val.1, (Finset.mem_filter.mp b.property).2.1⟩

def head {Λ : Finset Site} (b : Internal Λ) : ↥Λ :=
  ⟨target b.val, (Finset.mem_filter.mp b.property).2.2⟩

theorem action_eq (β : ℝ) (Λ : Finset Site) (w A : Profile N) :
    action β Λ w A = graphAction (tail (Λ := Λ)) head (fun _ => β) (fun x => w x.val)
      (fun x => A x.val) := by
  funext η
  let F (b : Site × Fin 3) : ℝ := ⟪field Λ 0 η b.1, field Λ 0 η (target b)⟫_ℝ
  have hs : ∑ b ∈ incidentBonds Λ, F b =
      ∑ b ∈ (incidentBonds Λ).filter (fun b => b.1 ∈ Λ ∧ target b ∈ Λ), F b := by
    symm
    apply Finset.sum_filter_of_ne
    intro b _ hb
    constructor
    · by_contra hx
      exact hb (by simp [F, field, hx])
    · by_contra hx
      exact hb (by simp [F, field, hx])
  change β * ∑ b ∈ incidentBonds Λ, F b + source Λ w A η = _
  rw [hs, ← Finset.sum_coe_sort, Finset.mul_sum]
  unfold graphAction exchange source
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  have h₁ : b.val.1 ∈ Λ := (tail b).property
  have h₂ : target b.val ∈ Λ := (head b).property
  simp only [F, field, dite_eq_left h₁, dite_eq_left h₂]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Decay
end
