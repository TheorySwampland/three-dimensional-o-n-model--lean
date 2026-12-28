module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Piecewise

/-! The class selected by a finite distant report is stable under
continuous combinations of finitely many bounded readings. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ} {t : ℝ}
  {h : Realizes ν S p u Q}
  {I : Type*} {g : I → Annulus t} {B D L : ι → Set Site}
  {ρ η ζ : ι → Measure Spin} {X Y m n : ι → Reading} {a b : ℝ}

private def combine (F G : Decision I) (f : ℝ → ℝ → ℝ)
    (hf : Continuous (fun v : ℝ × ℝ => f v.1 v.2))
    (hb : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1, f x y ∈ Set.Icc (0:ℝ) 1) :
    Decision I where
  count := F.count + G.count
  label := Fin.append F.label G.label
  score := ⟨fun z => f (F.score (z ∘ Fin.castAdd G.count))
    (G.score (z ∘ Fin.natAdd F.count)),hf.comp
      ((F.score.continuous.comp (continuous_pi fun _ => continuous_apply _)).prodMk
        (G.score.continuous.comp (continuous_pi fun _ => continuous_apply _)))⟩
  range _ := hb _ (F.range _) _ (G.range _)

private theorem read_combine (F G : Decision I) (f : ℝ → ℝ → ℝ) (hf hb) (z : I → ℝ) :
    (combine F G f hf hb).read z = f (F.read z) (G.read z) := by
  have ha : select (Fin.append F.label G.label) z ∘ Fin.castAdd G.count = select F.label z := by
    funext i
    simp [select]
  have he : select (Fin.append F.label G.label) z ∘ Fin.natAdd F.count = select G.label z := by
    funext i
    simp [select]
  change f (F.score (select (Fin.append F.label G.label) z ∘ Fin.castAdd G.count))
    (G.score (select (Fin.append F.label G.label) z ∘ Fin.natAdd F.count)) = _
  rw [ha,he]
  rfl

theorem Piecewise.combine (hm : Piecewise h l j g B m) (hn : Piecewise h l j g B n)
    (f : ℝ → ℝ → ℝ) (hf : Continuous (fun v : ℝ × ℝ => f v.1 v.2))
    (hb : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1, f x y ∈ Set.Icc (0:ℝ) 1) :
    Piecewise h l j g B (fun i σ => f (m i σ) (n i σ)) := by
  cases hm with
  | @mk α _ _ _ q F hq hd =>
    cases hn with
    | @mk β _ _ _ r G hr he =>
      let s := fun i σ => (q i σ,r i σ)
      let H := fun v : α × β => Patch.combine (F v.1) (G v.2) f hf hb
      have hp := Piecewise.mk (h := h) (g := g) (j := j) s H
        (fun i => (hq i).prodMk (hr i)) ((hd.and he).mono fun _ hi _ _ hs =>
          Prod.ext (hi.1 hs) (hi.2 hs))
      have ht : switched h j g s H =
          fun i σ => f (switched h j g q F i σ) (switched h j g r G i σ) := by
        funext i σ
        exact read_combine (F (q i σ)) (G (r i σ)) f hf hb
          (fun k => Window.normalized h (j i) σ (g k).val)
      rwa [ht] at hp

theorem Piecewise.blend (hm : Piecewise h l j g B m) (hn : Piecewise h l j g B n)
    (ha : 0 < a) (hb : 0 < b) :
    Piecewise h l j g B (fun i σ => (a*m i σ+b*n i σ)/(a+b)) := by
  refine hm.combine hn (fun x y => (a*x+b*y)/(a+b)) (by fun_prop) fun x hx y hy => ?_
  exact ⟨div_nonneg (add_nonneg (mul_nonneg ha.le hx.1) (mul_nonneg hb.le hy.1))
    (add_pos ha hb).le,(div_le_one (add_pos ha hb)).mpr
      (add_le_add (mul_le_of_le_one_right ha.le hx.2) (mul_le_of_le_one_right hb.le hy.2))⟩

theorem Piecewise.zero : Piecewise h l j g B (fun _ _ => 0) := by
  let F : Decision I := ⟨0,Fin.elim0,0,fun _ => ⟨le_rfl,zero_le_one⟩⟩
  exact Piecewise.mk (fun _ _ => ()) (fun _ => F) (fun _ => measurable_const)
    (.of_forall fun _ _ _ _ => rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
