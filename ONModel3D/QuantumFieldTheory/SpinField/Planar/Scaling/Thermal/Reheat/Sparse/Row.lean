module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Sparse.Descend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Sparse.Relative

/-! An unnormalized sample is one signed site moment on a free row.
The two tables may use unrelated meshes, temperatures and units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Sparse

open Critical Critical.Interaction Collision Filter QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open Equator.Rigid.Reflect (scaled plus minus)
open Equator.Rigid.Sparse (Agree)
open Stress.Fusion.Charge (signs)
open Length (Band)
open Length.Return (Active)
open scoped Topology

variable {S : LatticeFamily} {P Q : FieldLaw 2} {η c C : ℝ}
    {b b' : ℕ → Band} {a z a' z' : ℕ → Spacing} {m : ℕ}

def table (b : ℕ → Band) (a z : ℕ → Spacing) (i : ℕ) : Kernel 2 :=
  scaled (XY.freeState (b i)) (z i).val (cell (a i))

def sample (b : ℕ → Band) (a : ℕ → Spacing) (x : Config 2 (m+m)) (i : ℕ) : ℝ :=
  (siteMoment (XY.freeState (b i)) ((plus (signs m m)).map (cell (a i) ∘ x))
    ((minus (signs m m)).map (cell (a i) ∘ x))).re

theorem observes (b : ℕ → Band) (a z : ℕ → Spacing) (m : ℕ) :
    Observes (m := m) (table b a z) (fun i => (z i).val ^ (m+m)) (sample b a) :=
  ⟨fun i => pow_pos (z i).property _,fun i _ => charge (Active.band (b i)) _ _ _ _⟩

theorem tracks (hS : IsRawField S) (h : Realization S b a z P) :
    Tracks (table b a z) (Equator.Magnetic.kernel P) := by
  refine ⟨Eventually.of_forall fun i =>
    ⟨_,_,_,Active.band (b i),rfl⟩,fun n l x hx => ?_⟩
  exact h.moving hS l hx (x := fun i => cell (a i) ∘ x)
    (Equator.Magnetic.rounded_limit h.fine tendsto_const_nhds)

def Compare (b : ℕ → Band) (a : ℕ → Spacing) (b' : ℕ → Band) (a' : ℕ → Spacing) (m : ℕ) : Prop :=
  ∃ W : Set (Config 2 (m+m)), Patch W ∧ Relative W (sample b a) (sample b' a')

theorem Compare.agree (h : Compare b a b' a' m) (hS : IsRawField S) (hg : Growth η c C)
    (hη : 0 < η) (hc : 0 < c) (ha : Realization S b a z P) (hb : Realization S b' a' z' Q)
    (hm : 1 ≤ m) : Agree (Equator.Magnetic.kernel P) (Equator.Magnetic.kernel Q) (m+m) := by
  have hP : P ∈ family S := ⟨_,_,_,ha⟩
  have hQ : Q ∈ family S := ⟨_,_,_,hb⟩
  obtain ⟨_,_,hr,hk,hk'⟩ := reconstructs hS hP
  obtain ⟨_,_,ht,hl,hl'⟩ := reconstructs hS hQ
  have hy : Function.Injective (![Pi.single 0 1,0] : Config 2 2) := by
    apply Matrix.injective_pair_iff_ne.mpr
    intro e
    simpa using congrFun e 0
  have he := (half hS hg hη hc hP).trans (half hS hg hη hc hQ).symm
  obtain ⟨W,hw,h'⟩ := h
  exact h'.agree (tracks hS ha) (tracks hS hb) hr hk hk' ht hl hl' hy he
    ((half hS hg hη hc hQ).trans_ne (by norm_num))
    (observes b a z m) (observes b' a' z' m) hw hm

theorem unique (hS : IsRawField S) (hg : Growth η c C)
    (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (ha : Realization S b a z P) (hb : Realization S b' a' z' Q)
    (h : ∃ᶠ m in atTop, Compare b a b' a' m) : P = Q := by
  have hP : P ∈ family S := ⟨_,_,_,ha⟩
  have hQ : Q ∈ family S := ⟨_,_,_,hb⟩
  refine (same hS hg hη hc hP hQ ?_).eq hS hg hη hc hC hP hQ
  exact (h.and_eventually (eventually_ge_atTop 1)).mono fun _ hm =>
    hm.1.agree hS hg hη hc ha hb hm.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Sparse
end
