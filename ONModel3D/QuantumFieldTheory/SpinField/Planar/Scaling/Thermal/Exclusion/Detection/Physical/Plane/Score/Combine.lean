module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Code
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Control

/-! Joint approximation under vacuum and the insertion is
closed under bounded Lipschitz operations on two scores. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Score

open Filter MeasureTheory Critical Uniqueness
open Wall (Pair vacuum rim)
open Wall.Separation (fieldMeasure Decision Annulus Clear)
open Wall.Separation.Patch
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest} {u : ℕ → ℕ}
    {Q : FieldLaw 2} {h : Realizes ν S p u Q} {t : ℝ}
    {ι I : Type*} {l : Filter ι} {j : ι → ℕ} {g : Sheet h l j t I}
    {L B D H J T R : ι → Set Site} {ρ η : ι → Measure (SpinConfiguration 2)}
    {X Y Z : ι → Reading} {ε a b : ℝ}

structure Merge where
  f : ℝ → ℝ → ℝ
  cont : Continuous (Function.uncurry f)
  bound : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1, f x y ∈ Set.Icc (0:ℝ) 1
  cost : ℝ
  pos : 0 < cost
  lip : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
    ∀ z ∈ Set.Icc (0:ℝ) 1, ∀ w ∈ Set.Icc (0:ℝ) 1,
      |f x y - f z w| ≤ cost * (|x-z| + |y-w|)

variable (M : Merge) {U V W N : Reading}

def Merge.act (F G : Decision I) : Decision I where
  count := F.count + G.count
  label := Fin.append F.label G.label
  score := ⟨fun z => M.f (F.score (z ∘ Fin.castAdd G.count)) (G.score (z ∘ Fin.natAdd F.count)),
    M.cont.comp ((F.score.continuous.comp (continuous_pi fun _ => continuous_apply _)).prodMk
      (G.score.continuous.comp (continuous_pi fun _ => continuous_apply _)))⟩
  range _ := M.bound _ (F.range _) _ (G.range _)

theorem Merge.eval (F G : Decision I) (z : I → ℝ) :
    (M.act F G).read z = M.f (F.read z) (G.read z) := by
  have ha : Wall.Separation.select (Fin.append F.label G.label) z ∘ Fin.castAdd G.count =
      Wall.Separation.select F.label z := by
    funext i
    simp [Wall.Separation.select]
  have hb : Wall.Separation.select (Fin.append F.label G.label) z ∘ Fin.natAdd F.count =
      Wall.Separation.select G.label z := by
    funext i
    simp [Wall.Separation.select]
  change M.f (F.score (Wall.Separation.select (Fin.append F.label G.label) z ∘ Fin.castAdd G.count))
    (G.score (Wall.Separation.select (Fin.append F.label G.label) z ∘ Fin.natAdd F.count)) = _
  rw [ha,hb]
  rfl

def Merge.value (U V : Reading) : Reading := fun σ => M.f (U σ) (V σ)

theorem Merge.valid (hu : Valid U) (hv : Valid V) : Valid (M.value U V) :=
  ⟨M.cont.measurable.comp (hu.1.prodMk hv.1),fun σ => M.bound _ (hu.2 σ) _ (hv.2 σ)⟩

theorem Merge.cost_le (μ : Measure (SpinConfiguration 2)) [IsFiniteMeasure μ]
    (hu : Valid U) (hv : Valid V) (hw : Valid W) (hn : Valid N) :
    loss μ (M.value U V) (M.value W N) ≤ M.cost * (loss μ U W + loss μ V N) := by
  have h₁ := (hu.gap hw).int μ
  have h₂ := (hv.gap hn).int μ
  rw [loss,loss,loss,← integral_add h₁ h₂,← integral_const_mul]
  exact integral_mono (((M.valid hu hv).gap (M.valid hw hn)).int μ)
    ((h₁.add h₂).const_mul M.cost) (fun σ => M.lip _ (hu.2 σ) _ (hv.2 σ) _ (hw.2 σ) _ (hn.2 σ))

def Both (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ) (t : ℝ)
    (η : ι → Measure (SpinConfiguration 2)) (X : ι → Reading) : Prop :=
  ∀ ε > (0:ℝ), ∃ F : Decision (Annulus t), ∀ᶠ i in l,
    loss vacuum (X i) (F.lattice h (j i)) < ε ∧ loss (η i) (X i) (F.lattice h (j i)) < ε

theorem Merge.combine [∀ i, IsFiniteMeasure (η i)] (hS : IsRawField S)
    (hx : Both h l j t η X) (hy : Both h l j t η Y)
    (hu : ∀ i, Valid (X i)) (hv : ∀ i, Valid (Y i)) :
    Both h l j t η (fun i => M.value (X i) (Y i)) := by
  intro ε hε
  let e := ε/M.cost/2
  have he : 0 < e := half_pos (div_pos hε M.pos)
  obtain ⟨F,hF⟩ := hx _ he
  obtain ⟨G,hG⟩ := hy _ he
  refine ⟨M.act F G,?_⟩
  filter_upwards [hF,hG] with i hi hj
  have hp : (M.act F G).lattice h (j i) = M.value (F.lattice h (j i)) (G.lattice h (j i)) :=
    funext fun _ => M.eval _ _ _
  have hE : M.cost * (e+e) = ε := by rw [add_halves,mul_div_cancel₀ _ M.pos.ne']
  rw [hp]
  constructor
  · exact (M.cost_le _ (hu i) (hv i) (lattice_valid h hS F (j i))
      (lattice_valid h hS G (j i))).trans_lt
      ((mul_lt_mul_of_pos_left (add_lt_add hi.1 hj.1) M.pos).trans_eq hE)
  exact (M.cost_le _ (hu i) (hv i) (lattice_valid h hS F (j i))
    (lattice_valid h hS G (j i))).trans_lt
    ((mul_lt_mul_of_pos_left (add_lt_add hi.2 hj.2) M.pos).trans_eq hE)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Score
end
