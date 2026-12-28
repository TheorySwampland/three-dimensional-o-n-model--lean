module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare.Weighted
import Mathlib.Order.Filter.AtTopBot.Finite

/-! Recover a vector unit from a prepared scalar sum of squares.
The final lift is indexed by the original lattice visits, so the
successor in a velocity estimate still denotes the next mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare

open Filter
open scoped Topology

variable {X Y ι κ : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype ι] [Fintype κ]
    {x : ℕ → X} {y : ℕ → Y} {π : Y → X} {σ τ : ℕ → ℕ}

theorem Pull.indexed (h : Pull (x ∘ σ) y π τ) (hσ : Tendsto σ atTop atTop) :
    ∃ ρ : ℕ → ℕ, Tendsto ρ atTop atTop ∧ ∃ v : ℕ → Y,
      Tendsto v (map (σ ∘ ρ) atTop) (𝓝 0) ∧ ∀ᶠ n in map (σ ∘ ρ) atTop, π (v n) = x n := by
  obtain ⟨φ,hφ,he⟩ := strictMono_subseq_of_tendsto_atTop (hσ.comp h.index)
  let v := (y ∘ φ) ∘ Function.invFun ((σ ∘ τ) ∘ φ)
  have hv (n) : v ((σ ∘ (τ ∘ φ)) n) = y (φ n) :=
    congrArg (y ∘ φ) (Function.leftInverse_invFun he.injective n)
  refine ⟨τ ∘ φ,h.index.comp hφ.tendsto_atTop,v,tendsto_map'_iff.mpr ?_,eventually_map.mpr ?_⟩
  · exact (h.near.comp hφ.tendsto_atTop).congr fun n => (hv n).symm
  filter_upwards [hφ.tendsto_atTop.eventually h.lift] with n hn
  rw [hv]
  exact hn

variable {f : X → κ → ℝ}

def square (f : X → κ → ℝ) : X → ℝ := profile (fun _ => 1) (fun i z => f z i)

theorem square_analytic (hf : ∀ i, AnalyticAt ℝ (fun z => f z i) 0) :
    AnalyticAt ℝ (square f) 0 := profile_analytic _ hf

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem square_zero (f : X → κ → ℝ) (z : X) : square f z = 0 ↔ f z = 0 := by
  rw [square,profile_eq_zero (fun _ => one_ne_zero)]
  exact ⟨fun h => funext h,fun h i => congrFun h i⟩

theorem vector (hf : ∀ i, AnalyticAt ℝ (fun z => f z i) 0)
    (h : Solved (square f) x) (hz : f 0 = 0) :
    ∃ (ι : Type) (_ : Fintype ι) (π : (ι → ℝ) → X) (a : ι →₀ ℕ) (y : ℕ → ι → ℝ) (τ : ℕ → ℕ),
      Pull x y π τ ∧ a ≠ 0 ∧ Factored (f ∘ π) a 0 := by
  have he : Solved (fun z => (1:ℝ) * square f z) x :=
    h.congr (Eventually.of_forall fun z => one_mul _)
  obtain ⟨ι,_,y,π,τ,a,g,_,hπ,_,hg,⟨i,hi⟩,hd⟩ :=
    weighted (d := fun _ => 1) (w := fun _ => 1) (D := fun _ : X => 1)
      hf analyticAt_const one_ne_zero (fun _ => one_ne_zero) (fun _ => one_mul _) he
  have hne : a ≠ 0 := by
    intro ha
    have h₀ := hd.self_of_nhds i
    simp [hπ.zero,hz,ha,mono] at h₀
    exact hi h₀.symm
  refine ⟨ι,inferInstance,π,a,y,τ,hπ,hne,fun z j => g j z,
    continuousAt_pi.mpr fun j => (hg j).continuousAt,
    fun h₀ => hi (congrFun h₀ i),?_⟩
  filter_upwards [hd] with z h
  funext j
  rw [Function.comp_apply,h j,pow_one]
  rfl

theorem lift (hf : ∀ i, AnalyticAt ℝ (fun z => f z i) 0) (hz : f 0 = 0)
    (h : Resolves (square f)) (hσ : Tendsto σ atTop atTop)
    (hx : Tendsto (x ∘ σ) atTop (𝓝 0)) :
    ∃ τ : ℕ → ℕ, Tendsto τ atTop atTop ∧
      ∃ (ι : Type) (_ : Fintype ι) (π : (ι → ℝ) → X) (a : ι →₀ ℕ) (y : ℕ → ι → ℝ),
        AnalyticAt ℝ π 0 ∧ π 0 = 0 ∧ a ≠ 0 ∧ Factored (f ∘ π) a 0 ∧
        Tendsto y (map (σ ∘ τ) atTop) (𝓝 0) ∧ ∀ᶠ n in map (σ ∘ τ) atTop, π (y n) = x n := by
  obtain ⟨ι,_,π,a,u,_,hu,ha,he⟩ := vector hf (h _ hx) hz
  obtain ⟨τ,hτ,y,hy,hp⟩ := hu.indexed hσ
  exact ⟨τ,hτ,ι,inferInstance,π,a,y,hu.analytic,hu.zero,ha,he,hy,hp⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare
end
