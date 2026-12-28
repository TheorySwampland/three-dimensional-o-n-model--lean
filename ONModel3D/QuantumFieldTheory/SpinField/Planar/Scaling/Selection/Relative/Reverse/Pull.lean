module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Reverse.Event
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Marginal

/-! Pull a finite indicator through the stochastic block channel.
Inserting a new site multiplies the previous test by that single
output probability. The calculation is on fine atoms and does not
factor their probability law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Reverse.Events

open Reference Module
open Meet.Reading (project)
open Meet.Reading.Reverse (support)
open scoped Classical

variable {A ι : Type} [Fintype A] {c : ℕ} (K : Channel c A)
    {W : Type*} [AddCommGroup W] [Module (MvPowerSeries ι ℝ) W]
    (C : Events A ι W) {S T : Finset Site} {i : Site}

def pull (S : Finset Site) (x : ↥S → A) : Module.End (MvPowerSeries ι ℝ) W :=
  ∑ y, MvPowerSeries.C (σ := ι) ((K.block S y).mass x) • C.mark (K.support S) y

theorem pull_apply (S : Finset Site) (x : ↥S → A) (w : W) :
    C.pull K S x w =
      ∑ y, MvPowerSeries.C (σ := ι) ((K.block S y).mass x) • C.mark (K.support S) y w := by
  simp only [pull,LinearMap.sum_apply,LinearMap.smul_apply]

theorem pull_empty (x : ↥(∅ : Finset Site) → A) (w : W) : C.pull K ∅ x w = w := by
  have he (y) : (K.block ∅ y).mass x = 1 :=
    Fintype.prod_empty (fun i => (K.rule (y ∘ K.address i)).mass (x i))
  simp only [pull_apply,he,map_one,one_smul,C.total]

theorem pull_atom (h : S ⊆ T) (x : ↥S → A) (y : ↥(K.support T) → A) (w : W) :
    C.pull K S x (C.mark (K.support T) y w) =
      MvPowerSeries.C (σ := ι) ((K.block S (project (support K h) y)).mass x) • C.mark (K.support T) y w := by
  rw [pull_apply,Finset.sum_eq_single_of_mem (project (support K h) y) (Finset.mem_univ _)]
  · rw [C.nested (support K h),ite_eq_left rfl]
  intro v _ hv
  rw [C.nested (support K h),ite_eq_right (Ne.symm hv),smul_zero]

omit [Fintype A] in
private theorem extend [Nonempty A] (S : Finset Site) (x : ↥S → A) :
    ∃ z : Site → A, S.restrict (π := fun _ => A) z = x := by
  refine ⟨fun j => if h : j ∈ S then x ⟨j,h⟩ else Classical.arbitrary A,?_⟩
  funext j
  exact dite_eq_left j.property

private theorem mass (S : Finset Site) (x y : Site → A) :
    (K.block S ((K.support S).restrict y)).mass (S.restrict x) =
      ∏ j ∈ S, (K.rule (K.input y j)).mass (x j) :=
  Finset.prod_coe_sort S (fun j => (K.rule (K.input y j)).mass (x j))

theorem insert_mass (h : i ∉ S) (x : ↥(insert i S) → A)
    (y : ↥(K.support (insert i S)) → A) :
    (K.block (insert i S) y).mass x =
      (K.block {i} (project (support K (Finset.singleton_subset_iff.mpr
        (Finset.mem_insert_self i S))) y)).mass (head i S x) *
      (K.block S (project (support K (Finset.subset_insert i S)) y)).mass (tail i S x) := by
  let := show Nonempty A from ⟨x ⟨i,Finset.mem_insert_self _ _⟩⟩
  obtain ⟨z,rfl⟩ := extend _ x
  obtain ⟨v,rfl⟩ := extend _ y
  change _ = (K.block {i} ((K.support {i}).restrict v)).mass
    (({i} : Finset Site).restrict z) * (K.block S ((K.support S).restrict v)).mass (S.restrict z)
  rw [mass,mass,mass,Finset.prod_insert h,Finset.prod_singleton]

theorem insert_pull (h : i ∉ S) (x : ↥(insert i S) → A) (w : W) :
    C.pull K (insert i S) x w = C.pull K S (tail i S x) (C.pull K {i} (head i S x) w) := by
  suffices C.pull K (insert i S) x =
      (C.pull K S (tail i S x)).comp (C.pull K {i} (head i S x)) from DFunLike.congr_fun this w
  apply C.by_atoms (K.support (insert i S))
  intro y v
  rw [LinearMap.comp_apply,C.pull_atom K (Finset.Subset.refl _),
    C.pull_atom K (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self i S)),map_smul,
    C.pull_atom K (Finset.subset_insert i S)]
  change MvPowerSeries.C (σ := ι) ((K.block (insert i S) y).mass x) • C.mark _ y v = _
  rw [insert_mass K h,map_mul,mul_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Reverse.Events
end
