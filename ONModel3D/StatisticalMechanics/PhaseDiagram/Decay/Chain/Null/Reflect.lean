module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Linear

/-! Words of labels under maps of the sites and under conjugation. The mirror image of a word
has its signs changed, and the reflected square of a combination of words is a double sum of
means, item 3 of the survey. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {R : ℕ}
  {θ : Site → Site} {a : Atom} {V W : List Atom} {T : List (ℝ × List Atom)}

/-- The label moved by a map of the sites. -/
def Atom.push (θ : Site → Site) : Atom → Atom
  | .pole s x => .pole s (θ x)
  | .wave s w => .wave s (w.mapDomain θ)

/-- The label with the opposite sign. -/
def Atom.flip : Atom → Atom
  | .pole s x => .pole (!s) x
  | .wave s w => .wave (!s) w

/-- The image of a word under a map of the sites, with the signs changed. -/
def mirrored (θ : Site → Site) (W : List Atom) : List Atom := W.map fun a => (a.push θ).flip

theorem push_value (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (θ : Site → Site) (a : Atom) (σ : SpinConfiguration N) :
    (a.push θ).value i j ν R σ = a.value i j ν R (σ ∘ θ) := by
  cases a with
  | pole s x => rfl
  | wave s w =>
    simp only [Atom.push,Atom.value]
    rw [Finsupp.sum_mapDomain_index (by simp) (by intros; push_cast; ring)]
    rfl

theorem signed_not (s : Bool) (z : ℂ) : signed (!s) z = conj (signed s z) := by
  cases s <;> simp [signed]

theorem flip_value (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (a : Atom) (σ : SpinConfiguration N) :
    a.flip.value i j ν R σ = conj (a.value i j ν R σ) := by
  cases a <;> simp only [Atom.flip,Atom.value,signed_not,map_div₀,Complex.conj_ofReal]

theorem value_push (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (θ : Site → Site) (W : List Atom) (σ : SpinConfiguration N) :
    value i j ν R (W.map (Atom.push θ)) σ = value i j ν R W (σ ∘ θ) := by
  simp only [value,List.map_map,Function.comp_def,push_value]

/-- The conjugate of a word read on the reflected configuration. -/
theorem value_mirrored (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (θ : Site → Site) (W : List Atom) (σ : SpinConfiguration N) :
    value i j ν R (mirrored θ W) σ = conj (value i j ν R W (σ ∘ θ)) := by
  simp only [value,mirrored,List.map_map,Function.comp_def,flip_value,push_value,map_list_prod]

theorem value_append (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (V W : List Atom) (σ : SpinConfiguration N) :
    value i j ν R (V ++ W) σ = value i j ν R V σ * value i j ν R W σ := by
  simp [value]

theorem region_flip (a : Atom) : a.flip.region = a.region := by cases a <;> rfl

theorem weight_flip (a : Atom) : a.flip.weight = a.weight := by cases a <;> rfl

theorem region_push {x : Site} (hx : x ∈ (a.push θ).region) : ∃ y ∈ a.region, θ y = x := by
  classical
  cases a with
  | pole s y => exact ⟨y,Finset.mem_singleton_self y,(Finset.mem_singleton.mp hx).symm⟩
  | wave s w => exact Finset.mem_image.mp (Finsupp.mapDomain_support hx)

private theorem size_add (f g : Site →₀ ℝ) : ((f + g).sum fun _ a => |a|) ≤
    (f.sum fun _ a => |a|) + g.sum fun _ a => |a| := by
  classical
  have h (e : Site →₀ ℝ) (he : e.support ⊆ f.support ∪ g.support) :
      (e.sum fun _ a => |a|) = ∑ x ∈ f.support ∪ g.support, |e x| :=
    Finsupp.sum_of_support_subset _ he _ fun _ _ => abs_zero
  rw [h _ Finsupp.support_add,h f Finset.subset_union_left,h g Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ => abs_add_le _ _

theorem weight_push (θ : Site → Site) (a : Atom) : (a.push θ).weight ≤ a.weight := by
  classical
  cases a with
  | pole s y => exact le_rfl
  | wave s w =>
    simp only [Atom.push,Atom.weight]
    induction w using Finsupp.induction with
    | zero => simp
    | single_add x b f hx _ ih =>
      have h1 : ((Finsupp.single x b + f).sum fun _ a => |a|) = |b| + f.sum fun _ a => |a| := by
        rw [Finsupp.sum_add_index_of_disjoint]
        · rw [Finsupp.sum_single_index abs_zero]
        · exact Finset.disjoint_of_subset_left Finsupp.support_single_subset
            (Finset.disjoint_singleton_left.mpr hx)
      rw [Finsupp.mapDomain_add,Finsupp.mapDomain_single,h1]
      refine (size_add _ _).trans ?_
      rw [Finsupp.sum_single_index abs_zero]
      gcongr

/-- A word only reads the sites of its labels. -/
theorem value_congr {σ τ : SpinConfiguration N} (h : ∀ a ∈ W, ∀ x ∈ a.region, σ x = τ x) :
    value i j ν R W σ = value i j ν R W τ := by
  refine congrArg List.prod (List.map_congr_left fun a ha => ?_)
  have h1 := h a ha
  cases a with
  | pole s x => simp only [Atom.value,h1 x (Finset.mem_singleton_self x)]
  | wave s w =>
    simp only [Atom.value]
    exact congrArg (fun z => signed s z / _) (Finset.sum_congr rfl fun x hx => by
      simp only [h1 x hx])

theorem mean_append_comm (V W : List Atom) :
    mean i j ν R (V ++ W) = mean i j ν R (W ++ V) := by
  simp only [mean,value_append,mul_comm]

theorem mean_mirrored (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (V W : List Atom) (θ : Site → Site) :
    (∫ σ, value i j ν R V σ * conj (value i j ν R W (σ ∘ θ)) ∂ν.toMeasure).re =
      mean i j ν R (V ++ mirrored θ W) := by
  simp only [mean,value_append,value_mirrored]

theorem continuous_combination (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (R : ℕ) (T : List (ℝ × List Atom)) : Continuous (combination i j ν R T) := by
  induction T with
  | nil =>
    change Continuous fun _ : SpinConfiguration N => (0:ℂ)
    exact continuous_const
  | cons t T ih =>
    have h : combination i j ν R (t :: T) = fun σ =>
        (t.1 : ℂ) * value i j ν R t.2 σ + combination i j ν R T σ := by
      funext σ
      simp [combination]
    rw [h]
    exact (continuous_const.mul (continuous_value i j ν R t.2)).add ih

/-- A combination times a word. -/
theorem combination_mean (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (T : List (ℝ × List Atom)) {F : SpinConfiguration N → ℂ} (hF : Continuous F) :
    (∫ σ, combination i j ν R T σ * F σ ∂ν.toMeasure).re =
      (T.map fun t => t.1 * (∫ σ, value i j ν R t.2 σ * F σ ∂ν.toMeasure).re).sum := by
  induction T with
  | nil => simp [combination]
  | cons t T ih =>
    have h (σ : SpinConfiguration N) : combination i j ν R (t :: T) σ * F σ =
        (t.1 : ℂ) * (value i j ν R t.2 σ * F σ) + combination i j ν R T σ * F σ := by
      simp only [combination,List.map_cons,List.sum_cons]
      ring
    have hi {G : SpinConfiguration N → ℂ} (hG : Continuous G) : Integrable G ν.toMeasure :=
      hG.integrable_of_hasCompactSupport (.of_compactSpace _)
    simp only [h]
    have h1 : Integrable (fun σ => (t.1 : ℂ) * (value i j ν R t.2 σ * F σ)) ν.toMeasure :=
      (hi ((continuous_value i j ν R t.2).mul hF)).const_mul _
    have h2 : Integrable (fun σ => combination i j ν R T σ * F σ) ν.toMeasure :=
      hi ((continuous_combination i j ν R T).mul hF)
    rw [integral_add h1 h2,integral_const_mul,Complex.add_re,
      Complex.re_ofReal_mul,ih,List.map_cons,List.sum_cons]

/-- The reflected square of a combination times a word is a double sum of means. -/
theorem combination_square (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (T : List (ℝ × List Atom)) (θ : Site → Site) (hθ : Continuous fun σ : SpinConfiguration N => σ ∘ θ)
    (V : List Atom) :
    (∫ σ, combination i j ν R T σ * conj (combination i j ν R T (σ ∘ θ)) * value i j ν R V σ
      ∂ν.toMeasure).re = (T.map fun t => t.1 * (T.map fun t' => t'.1 *
        mean i j ν R (t.2 ++ (mirrored θ t'.2 ++ V))).sum).sum := by
  have hc : Continuous fun σ => conj (combination i j ν R T (σ ∘ θ)) :=
    Complex.continuous_conj.comp ((continuous_combination i j ν R T).comp hθ)
  simp only [mul_assoc]
  have hd : Continuous fun σ => conj (combination i j ν R T (σ ∘ θ)) * value i j ν R V σ :=
    hc.mul (continuous_value i j ν R V)
  rw [combination_mean i j ν R T hd]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  congr 1
  have h1 (σ : SpinConfiguration N) : conj (combination i j ν R T (σ ∘ θ)) =
      combination i j ν R (T.map fun t => (t.1,mirrored θ t.2)) σ := by
    simp only [combination,map_list_sum,List.map_map,Function.comp_def,map_mul,
      Complex.conj_ofReal,value_mirrored]
  have h2 (σ : SpinConfiguration N) : value i j ν R t.2 σ *
      (conj (combination i j ν R T (σ ∘ θ)) * value i j ν R V σ) =
        combination i j ν R (T.map fun t => (t.1,mirrored θ t.2)) σ *
          (value i j ν R t.2 σ * value i j ν R V σ) := by
    rw [h1]
    ring
  simp only [h2]
  have he : Continuous fun σ => value i j ν R t.2 σ * value i j ν R V σ :=
    (continuous_value i j ν R t.2).mul (continuous_value i j ν R V)
  rw [combination_mean i j ν R _ he,List.map_map]
  congr 1
  refine List.map_congr_left fun t' _ => ?_
  simp only [Function.comp_apply,mean,value_append]
  congr 3
  funext σ
  ring

theorem continuous_mirror (n : Normal) (k : ℤ) :
    Continuous fun σ : SpinConfiguration N => σ ∘ n.mirror k :=
  continuous_pi fun x => continuous_apply (n.mirror k x)

/-- The reflected square of a combination. -/
theorem echo_combination (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (T : List (ℝ × List Atom)) (n : Normal) (k : ℤ) :
    echo ν n k (combination i j ν R T) = (T.map fun t => t.1 * (T.map fun t' => t'.1 *
      mean i j ν R (t.2 ++ mirrored (n.mirror k) t'.2)).sum).sum := by
  have h := combination_square i j ν R T (n.mirror k) (continuous_mirror n k) []
  simp only [List.append_nil] at h
  rw [← h,echo]
  have hc : Continuous fun σ => combination i j ν R T σ *
      conj (combination i j ν R T (σ ∘ n.mirror k)) :=
    (continuous_combination i j ν R T).mul (Complex.continuous_conj.comp
      ((continuous_combination i j ν R T).comp (continuous_mirror n k)))
  have h1 (σ : SpinConfiguration N) : value i j ν R [] σ = 1 := by simp [value]
  simp only [h1,mul_one]
  exact integral_re (hc.integrable_of_hasCompactSupport (.of_compactSpace _))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
