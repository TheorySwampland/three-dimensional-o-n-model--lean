module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Remote

/-! A magnetic detector from two readings of one local label.
Under ordinary sampling the readings agree in mean. The second
reading changes by a definite amount when the charge is inserted. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation

open Critical MeasureTheory Filter Uniqueness
open scoped Topology

namespace Decision

variable {I : Type*} (F G : Decision I) {c : ℝ}

def difference (hc : 0 < c) : Decision I where
  count := F.count + G.count
  label := Fin.append F.label G.label
  score := ⟨fun z => min 1 (|F.score (z ∘ Fin.castAdd G.count) -
    G.score (z ∘ Fin.natAdd F.count)| / c), by
      apply continuous_const.min
      apply Continuous.div_const
      apply Continuous.abs
      exact (F.score.continuous.comp (continuous_pi fun _ => continuous_apply _)).sub
        (G.score.continuous.comp (continuous_pi fun _ => continuous_apply _))⟩
  range _ := ⟨le_min zero_le_one (div_nonneg (abs_nonneg _) hc.le),min_le_left ..⟩

theorem read_difference (hc : 0 < c) (z : I → ℝ) :
    (F.difference G hc).read z = min 1 (|F.read z - G.read z| / c) := by
  have ha : select (Fin.append F.label G.label) z ∘ Fin.castAdd G.count = select F.label z := by
    funext i
    simp [select]
  have hb : select (Fin.append F.label G.label) z ∘ Fin.natAdd F.count = select G.label z := by
    funext i
    simp [select]
  change min 1 (|F.score (select (Fin.append F.label G.label) z ∘ Fin.castAdd G.count) -
    G.score (select (Fin.append F.label G.label) z ∘ Fin.natAdd F.count)| / c) = _
  rw [ha,hb]
  rfl

end Decision

namespace Patch

variable {X Y F G : Reading} {c : ℝ}

private theorem left (hc : 0 < c) (x f g : ℝ) :
    c * min 1 (|f-g| / c) ≤ |x-f| + |x-g| := by
  have he := (le_div_iff₀' hc).mp (min_le_right (1:ℝ) (|f-g| / c))
  rw [abs_sub_comm x f]
  exact he.trans (abs_sub_le ..)

private theorem right (hc : 0 < c) (x y f g : ℝ) (he : c ≤ |x-y|) :
    c * (1 - min 1 (|f-g| / c)) ≤ |x-f| + |y-g| := by
  rcases le_total 1 (|f-g| / c) with h | h
  · rw [min_eq_left h,sub_self,mul_zero]
    positivity
  have hm : c * (|f-g| / c) = |f-g| := by field_simp
  rw [min_eq_right h,mul_sub,mul_one,hm,abs_sub_comm y g]
  linarith only [he,abs_sub_le x f y,abs_sub_le f g y]

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ}
  {t : ℝ} {a b w : ι → Reading} {H D R : ι → Set Site}

theorem risk (h : Realizes ν S p u Q) (hS : IsRawField S)
    (D E : Decision (Annulus t)) (q : Pair) (n : ℕ) (hc : 0 < c)
    (hx : Valid X) (hy : Valid Y) (hg : ∀ σ, c ≤ |X σ - Y σ|) :
    c * (D.difference E hc).scoreError h q n ≤
      (loss vacuum X (D.lattice h n) + loss vacuum X (E.lattice h n)) +
      (loss (fieldMeasure q).toMeasure X (D.lattice h n) +
        loss (fieldMeasure q).toMeasure Y (E.lattice h n)) := by
  let μ := (fieldMeasure q).toMeasure
  have ha := lattice_valid h hS D n
  have hb := lattice_valid h hS E n
  have hd := lattice_valid h hS (D.difference E hc) n
  have he (σ : Spin) : (D.difference E hc).lattice h n σ =
      min 1 (|D.lattice h n σ - E.lattice h n σ| / c) :=
    D.read_difference E hc (Annulus.read t (Window.normalized h n σ))
  rw [Decision.scoreError,mul_add]
  refine add_le_add ?_ ?_
  · have h₁ := (hx.gap ha).int vacuum
    have h₂ := (hx.gap hb).int vacuum
    unfold loss
    rw [← integral_const_mul,← integral_add h₁ h₂]
    refine integral_mono ((hd.int vacuum).const_mul c) (h₁.add h₂) fun σ => ?_
    change c * (D.difference E hc).lattice h n σ ≤ _
    rw [he]
    exact left hc _ _ _
  · have h₁ := (hx.gap ha).int μ
    have h₂ := (hy.gap hb).int μ
    unfold loss
    rw [← integral_const_mul,← integral_add h₁ h₂]
    refine integral_mono (((integrable_const (1:ℝ)).sub' (hd.int μ)).const_mul c)
      (h₁.add h₂) fun σ => ?_
    change c * (1 - (D.difference E hc).lattice h n σ) ≤ _
    rw [he]
    exact right hc _ _ _ _ (hg σ)

/-- One angular reading has a magnetic representative on the patch.
A matching reading on the rest of the wall is required only at the
angular level. Its magnetic representative follows by weak projection. -/
theorem clear (h : Realizes ν S p u Q) (hS : IsRawField S)
    {P : ι → Pair} (hc : 0 < c)
    (ha : ∀ i, Valid (a i)) (hb : ∀ i, Valid (b i)) (hw : ∀ i, Valid (w i))
    (hgap : ∀ i σ, c ≤ |a i σ - w i σ|)
    (had : ∀ i, DependsOn (a i) (D i)) (hbh : ∀ i, DependsOn (b i) (H i))
    (hhr : ∀ i, H i ⊆ R i)
    (ha' : Strong h l j t D a) (hb' : Weak h l j t H R)
    (hD : Dominates l D (fun _ => vacuum) (fun i => (fieldMeasure (P i)).toMeasure))
    (hR : Dominates l R (fun _ => vacuum) (fun i => (fieldMeasure (P i)).toMeasure))
    (h₁ : Tendsto (fun i => loss vacuum (a i) (b i)) l (𝓝 0))
    (h₂ : Tendsto (fun i => loss (fieldMeasure (P i)).toMeasure (w i) (b i)) l (𝓝 0)) :
    Clear h l j P t := by
  intro ε hε
  let δ := c*ε/8
  have hp : 0 < δ := by unfold δ; positivity
  obtain ⟨F,hF⟩ := ha'.both hS ha had hD hp
  have hs := hb'.strong hS ha hb hbh ha' h₁
  obtain ⟨G,hG⟩ := hs.both hS hb (fun i => (hbh i).mono (hhr i)) hR hp
  refine ⟨F.difference G hc,?_⟩
  filter_upwards [hF,hG,h₁.eventually_lt_const hp,h₂.eventually_lt_const hp] with i hf hg hx hy
  apply (mul_lt_mul_iff_right₀ hc).mp
  have hv := lattice_valid h hS G (j i)
  have hu := triangle (μ := vacuum) (ha i) (hb i) hv
  have he := triangle (μ := (fieldMeasure (P i)).toMeasure) (hw i) (hb i) hv
  have h₀ : c*ε = 8*δ := by unfold δ; ring
  refine (risk h hS F G (P i) _ hc (ha i) (hw i) (hgap i)).trans_lt ?_
  linarith only [hu,he,h₀,hp,hf.1,hf.2,hg.1,hg.2,hx,hy]

end Patch
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation
