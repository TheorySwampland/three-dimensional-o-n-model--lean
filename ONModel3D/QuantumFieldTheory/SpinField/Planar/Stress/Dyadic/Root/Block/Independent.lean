module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Private
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Mark

/-! After fixing the common phase, a separated set of blocks uses
disjoint sets of height coefficients and disjoint Gaussian coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open StatisticalMechanics

namespace Block

open ProbabilityTheory
open scoped Classical

variable {I : Type}

abbrev Input (I : Type) := Height.Table × (I × Fin 2 → ℝ)

/-- At fixed spins the score uses only the listed report coordinates.
The other grid has already been fixed. -/
def Uses (N : Nets) (b : Bool) (w : Point 2) (j : I → Nets.Label)
    (A : Finset I) (F : Input I → Observable) : Prop :=
  ∀ x y : Input I, (∀ i ∈ A, (j i).1 = b →
      Height.level N.k N.D (w,x.1) (j i).2 = Height.level N.k N.D (w,y.1) (j i).2) →
    (∀ i ∈ A, ∀ a, x.2 (i,a) = y.2 (i,a)) → ∀ σ, F x σ = F y σ

def privateCells (N : Nets) (b : Bool) (w : Point 2) (j : I → Nets.Label)
    (A : Finset I) : Finset Site :=
  (A.filter fun i => (j i).1 = b).biUnion fun i =>
    Height.active (Height.point N.k N.D (j i).2 - w)

variable (N : Nets) (ω : Nets.Sample) (b : Bool) (w : Point 2) (j : I → Nets.Label)
    (A : Site → Finset I) {S : Finset Site} {c : Site} {L : ℕ}

theorem private_disjoint (hS : (S : Set Site).Pairwise (fun v u => 64 < ‖v-u‖))
    (hD : 0 < N.D) (hs : N.length b * N.D ≤ width L)
    (hn : ∀ v ∈ S, ∀ i ∈ A v, Near c L v (N.point ω (j i))) :
    Pairwise fun v u : ↥S =>
      Disjoint (privateCells N b w j (A v)) (privateCells N b w j (A u)) := by
  intro v u hvu
  have hd := hS v.property u.property (fun h => hvu (Subtype.ext h))
  refine Finset.disjoint_left.mpr fun t ht ht' => ?_
  obtain ⟨i,hi,h₁⟩ := Finset.mem_biUnion.mp ht
  obtain ⟨i',hi',h₂⟩ := Finset.mem_biUnion.mp ht'
  obtain ⟨h₃,h₄⟩ := Finset.mem_filter.mp hi
  obtain ⟨h₅,h₆⟩ := Finset.mem_filter.mp hi'
  have hv : Near c L v (N.point ω (b,(j i).2)) := by
    rw [← h₄]
    exact hn _ v.property _ h₃
  have hu : Near c L u (N.point ω (b,(j i').2)) := by
    rw [← h₆]
    exact hn _ u.property _ h₅
  exact Finset.disjoint_left.mp (Height.active_disjoint (height_apart hD hs hv hu hd w)) h₁ h₂

theorem noise_disjoint (hS : (S : Set Site).Pairwise (fun v u => 64 < ‖v-u‖))
    (hn : ∀ v ∈ S, ∀ i ∈ A v, Near c L v (N.point ω (j i))) :
    Pairwise fun v u : ↥S =>
      Disjoint (A v ×ˢ (Finset.univ : Finset (Fin 2))) (A u ×ˢ (Finset.univ : Finset (Fin 2))) := by
  intro v u hvu
  have hd := hS v.property u.property (fun h => hvu (Subtype.ext h))
  refine Finset.disjoint_left.mpr fun it ht ht' => ?_
  have he := points_apart (hn _ v.property it.1 (Finset.mem_product.mp ht).1)
    (hn _ u.property it.1 (Finset.mem_product.mp ht').1) hd
  rw [sub_self,norm_zero] at he
  exact (not_lt_of_ge (by positivity)) he

variable [Fintype I]

theorem independent (hS : (S : Set Site).Pairwise (fun v u => 64 < ‖v-u‖))
    (hD : 0 < N.D) (hs : N.length b * N.D ≤ width L)
    (hn : ∀ v ∈ S, ∀ i ∈ A v, Near c L v (N.point ω (j i)))
    {F : Site → Input I → Observable}
    (hf : ∀ v ∈ S, Measurable (Function.uncurry (F v)))
    (hu : ∀ v ∈ S, Uses N b w j (A v) (F v)) (σ : SpinConfiguration 2) :
    iIndepFun (fun v : ↥S => fun η => F v η σ) (Height.uniform.prod (Grid.noise I)) := by
  let : Inhabited unitInterval := ⟨0⟩
  have hξ : iIndepFun (fun i : I × Fin 2 => fun ξ : I × Fin 2 → ℝ => ξ i)
      (Grid.noise I) :=
    iIndepFun_pi (μ := fun _ : I × Fin 2 => gaussianReal 0 1)
      (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  refine independent_pair Height.independent hξ
    (fun v : ↥S => privateCells N b w j (A v))
    (fun v : ↥S => A v ×ˢ (Finset.univ : Finset (Fin 2)))
    (private_disjoint N ω b w j A hS hD hs hn)
    (noise_disjoint N ω j A hS hn)
    (fun v => (hf v v.property).comp measurable_prodMk_right) ?_
  intro v x y hxy hnoise
  apply hu v v.property x y
  · intro i hi hb
    exact Height.value_depends _ (fun t ht =>
      hxy t (Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,hb⟩,ht⟩))
  · exact fun i hi a => hnoise (i,a) (Finset.mem_product.mpr ⟨hi,Finset.mem_univ _⟩)

end Block

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
