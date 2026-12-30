module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Turn.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Turn.Regular
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Average
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The limiting reading of one centered root, as a function of its strain,
its public design and the outer points. It is linear in the strain and
covariant under orthogonal maps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Turn

open Critical Filter MeasureTheory Matrix
open QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Response.Root (Weight affine)
open scoped Topology

/-- The fixed data of a net at a physical size below the distance scale. -/
structure Scene (S : LatticeFamily) (Q : FieldLaw 2) (k : ℕ) (M : ℝ) (t : Spacing) (ρ : ℝ) :
    Prop where
  raw : IsRawField S
  growth : ∃ η c C : ℝ, 0 < η ∧ 0 < c ∧ 0 < C ∧ Growth η c C
  member : Q ∈ family S
  rate : 4 ≤ (k:ℝ)
  depth : 1 ≤ M
  positive : 0 < ρ
  small : ρ ≤ 1
  size : 204 * t.val * M ≤ ρ

variable (W : Grid.Window) (H : Grid.Marks) {k : ℕ} {M : ℝ} {t : Spacing}
variable {S : LatticeFamily} {Q : FieldLaw 2} {ρ : ℝ} {n : ℕ}
variable {O : Stress.Tensor} {g₀ : SpinGroup 3} {A B : Stress.Tensor} {ω : Grid.Net.Public H}
    {l : Fin n → Fin 2} {y : Config 2 n} {V U : ℝ}

theorem Scene.exists_net (h : Scene S Q k M t ρ) (y : Config 2 n) :
    Nonempty (NetRow S Q y t) := by
  obtain ⟨r⟩ := Design.exists_row h.member y
  exact ⟨{ r with
    ℓ := fun j => t.val / (r.a j).val
    exact := .of_forall fun j => mul_div_cancel₀ _ (r.a j).property.ne' }⟩

/-- The number V is the limit of the uncentered root on all realizations. -/
def Reads (S : LatticeFamily) (Q : FieldLaw 2) (k : ℕ) (M : ℝ) (t : Spacing) (A : Stress.Tensor)
    (ω : Grid.Net.Public H) (l : Fin n → Fin 2) (y : Config 2 n) (V : ℝ) : Prop :=
  ∀ r : NetRow S Q y t, Tendsto (fun j => entry (r.b j) (r.z j)
    (Response.Root.root (XY.freeState (r.b j)) M (affine A (layout W H k M ω))
      (Grid.Net.table W (XY.freeState (r.b j)) H k (r.ℓ j) M ω)) l (r.w j)) atTop (𝓝 V)

theorem Reads.unique (h : Scene S Q k M t ρ) (hV : Reads W H S Q k M t A ω l y V)
    (hU : Reads W H S Q k M t A ω l y U) : V = U := by
  obtain ⟨r⟩ := h.exists_net y
  exact tendsto_nhds_unique (hV r) (hU r)

theorem Scene.reads (h : Scene S Q k M t ρ) (A : Stress.Tensor) (ω : Grid.Net.Public H)
    (l : Fin n → Fin 2) (hy : Apart (2*ρ) y) : ∃ V, Reads W H S Q k M t A ω l y V := by
  obtain ⟨η,c,C,hη,hc,hC,hg⟩ := h.growth
  exact root_value W H k t ω h.raw hg hη hc hC h.rate h.depth (affine A (layout W H k M ω))
    h.positive h.small h.size Q l hy

theorem Reads.add (h : Scene S Q k M t ρ) (hV : Reads W H S Q k M t A ω l y V)
    (hU : Reads W H S Q k M t B ω l y U) : Reads W H S Q k M t (A + B) ω l y (V + U) := by
  have hk : 1 ≤ (k:ℝ) := by linarith [h.rate]
  intro r
  refine ((hV r).add (hU r)).congr fun j => ?_
  refine (entry_add (r.b j) (r.z j) (net_continuous W (XY.freeState (r.b j)) H (r.ℓ j) hk h.depth A ω)
    (net_continuous W (XY.freeState (r.b j)) H (r.ℓ j) hk h.depth B ω) l (r.w j)).symm.trans ?_
  exact congrArg (fun F => entry (r.b j) (r.z j) F l (r.w j))
    (net_add W (XY.freeState (r.b j)) H (r.ℓ j) hk h.depth A B ω).symm

theorem Reads.smul (hV : Reads W H S Q k M t A ω l y V) (s : ℝ) :
    Reads W H S Q k M t (s • A) ω l y (s * V) := by
  intro r
  refine ((hV r).const_mul s).congr fun j => ?_
  refine (entry_smul (r.b j) (r.z j) s _ l (r.w j)).symm.trans ?_
  exact congrArg (fun F => entry (r.b j) (r.z j) F l (r.w j))
    (net_smul W (XY.freeState (r.b j)) H (r.ℓ j) s A ω).symm

theorem Reads.turn (h : Scene S Q k M t ρ) (hO : Oᵀ * O = 1) (h₀ : ∀ x, Grid.turn g₀ x = O *ᵥ x)
    (hy : Apart (2*ρ) y) (hy' : Apart (2*ρ) (fun i => O *ᵥ y i))
    (hV : Reads W H S Q k M t A ω l y V) :
    Reads W H S Q k M t (O * A * Oᵀ) (act H g₀ ω) l (fun i => O *ᵥ y i) V := by
  obtain ⟨η,c,C,hη,hc,hC,hg⟩ := h.growth
  obtain ⟨U,h₁,h₂⟩ := root_turn W H k t h.raw hg hη hc hC h.rate h.depth h.positive h.small
    h.size Q hO h₀ A ω l hy hy'
  rw [hV.unique W H h h₁]
  exact h₂

/-- The limit of the pure outer word. -/
def wordValue (Q : FieldLaw 2) (l : Fin n → Fin 2) (y : Config 2 n) : ℝ :=
  mixedValue Q (Fin.elim0 : Fin 0 → Fin 2) Fin.elim0 l y

theorem Scene.word (h : Scene S Q k M t ρ) (l : Fin n → Fin 2) (hy : Apart (2*ρ) y)
    (r : Row S Q y) : Tendsto (fun j => entry (r.b j) (r.z j) (fun _ => 1) l (r.w j)) atTop
      (𝓝 (wordValue Q l y)) := by
  obtain ⟨η,c,C,hη,hc,hC,hg⟩ := h.growth
  have hi : Function.Injective y := fun i j hij => by
    by_contra hne
    have := hy.2 i j hne
    rw [hij,sub_self,norm_zero] at this
    linarith [h.positive]
  refine (mixed_limit r.real h.raw hg hη hc hC Fin.elim0 (f := Fin.elim0) (fun i => i.elim0) l hi
    h.positive (fun i => i.elim0) (fun i j hij => by linarith [hy.2 i j hij,h.positive])
      r.near).congr fun j => ?_
  exact congrArg (fun F => entry (r.b j) (r.z j) F l (r.w j)) (funext fun σ => by
    simp [product])

theorem Scene.word_turn (h : Scene S Q k M t ρ) (hO : Oᵀ * O = 1) (l : Fin n → Fin 2)
    (y : Config 2 n) : wordValue Q l (fun i => O *ᵥ y i) = wordValue Q l y := by
  refine Eq.trans ?_ (mixedValue_turn h.raw h.member hO Fin.elim0 Fin.elim0 l y)
  unfold wordValue
  congr 1
  exact funext fun i => i.elim0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Turn
end
