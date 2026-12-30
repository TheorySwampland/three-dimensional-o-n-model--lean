module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Controlled
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Quotient

/-! The covariance of a bond with a magnetic word in the compact table. It
converges along moving bonds, magnetic sites and doses, except at the zeros
of the limiting denominator. The zeros form a nowhere dense set which
depends on the critical magnetic law only. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation PowerSeries
open StatisticalMechanics.PhaseDiagram (LatticeBond)
open Exterior hiding insertion truncate
open Dose (term value table source score)
open Dose.Forest (thermal)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S} {u v : ℕ → ℕ}
    {hu : ∀ i, 0 < u i} {hv : ∀ i, 0 < v i} {k : ℕ} {X : Config 2 (k+k)} {Z : Config 2 1}
    {e : Fin 1 → Fin 3} {z z' : ℕ → Fin 1 → LatticeBond} {w w' : ℕ → Config 2 (k+k)}

/-- The covariance in the table of support M+1 with the dose t. -/
def tabled (ν : State) (S : LatticeFamily) (p : RealTest) (M R : ℕ) (hR : 0 < R) (t : ℝ)
    (z : Fin 1 → LatticeBond) (w : Config 2 (k+k)) : ℝ :=
  let τ := (table ν (Unit.T ν) (M+1) R t).toMeasure
  let θ := thermal ν (Unit.T ν) (M+1) R (z 0)
  (∫ σ, θ σ * Exterior.insertion ν S p R hR w σ ∂τ) -
    (∫ σ, θ σ ∂τ) * ∫ σ, Exterior.insertion ν S p R hR w σ ∂τ

theorem pinnedSeries_none {T : ℕ → ℝ} {M R K : ℕ} (hR : 0 < R) (z : Fin 0 → LatticeBond)
    {F : SpinConfiguration 2 → ℝ} (hF : Continuous F) :
    pinnedSeries ν T M R K z F = dressed ν T M R K F := by
  have hu : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by decide
  rw [pinnedSeries_eq hR z hF,hu,Finset.sum_singleton,absorbed_empty]
  simp only [Finset.univ_eq_empty,Finset.compl_empty,Finset.prod_empty,one_mul,dressed]

private theorem insertion_one (ν : State) (S : LatticeFamily) (p : RealTest) (R : ℕ) (hR : 0 < R)
    (Y : Config 2 (0+0)) : Exterior.insertion ν S p R hR Y = 1 := by
  funext σ
  simp [Exterior.insertion,gridWord,signal,StatisticalMechanics.PhaseDiagram.XY.re]

private theorem dressed_constant {T : ℕ → ℝ} {M R K : ℕ} :
    constantCoeff (dressed ν T M R K 1) = 1 := by
  rw [dressed,map_mul,Dose.Forest.constant_series _ _ (Dose.Cumulant.vacuum_empty _ _ _ _ _),
    Dose.source_zero,one_mul]
  simp

/-- The limiting vacuum series for each support radius. -/
theorem Meshes.vacuum (m : Meshes ν S hS p u hu v hv) (M : ℕ) : ∃ b : ℕ → ℝ,
    Controlled (fun i => dressed ν (Unit.T ν) (M+1) (u i) 12 1) b ∧
      Controlled (fun i => dressed ν (Unit.T ν) (M+1) (v i) 12 1) b := by
  let X₀ : Config 2 (0+0) := fun i => Fin.elim0 i
  let Z₀ : Config 2 0 := fun i => Fin.elim0 i
  let e₀ : Fin 0 → Fin 3 := fun i => Fin.elim0 i
  let z₀ : ℕ → Fin 0 → LatticeBond := fun _ i => Fin.elim0 i
  have hA (a : ℕ → ℕ) (ha : ∀ i, 0 < a i) : Approach a ha Z₀ e₀ X₀ z₀ (fun _ => X₀) :=
    ⟨⟨fun _ l => Fin.elim0 l,tendsto_pi_nhds.mpr fun l => Fin.elim0 l⟩,tendsto_const_nhds⟩
  obtain ⟨b,h₁,h₂⟩ := m.controlled M (Z := Z₀) (X := X₀) (e := e₀) (e' := e₀)
    (fun {i} => Fin.elim0 (i : Fin 0)) (fun i => Fin.elim0 (i : Fin 0)) (hA u hu) (hA v hv)
  have he (a : ℕ → ℕ) (ha : ∀ i, 0 < a i) (i : ℕ) :
      pinnedSeries ν (Unit.T ν) (M+1) (a i) 12 (z₀ i)
        (Exterior.insertion ν S p (a i) (ha i) X₀) = dressed ν (Unit.T ν) (M+1) (a i) 12 1 := by
    rw [insertion_one]
    exact pinnedSeries_none (ha i) _ (F := 1) continuous_const
  simp only [he] at h₁ h₂
  exact ⟨b,h₁,h₂⟩

theorem Meshes.table_limit {e' : Fin 1 → Fin 3} (m : Meshes ν S hS p u hu v hv) (M : ℕ)
    (hi : Function.Injective (Fin.append Z X)) (hb : ∀ i, ‖Fin.append Z X i‖ < 1)
    (h : Approach u hu Z e X z w) (h' : Approach v hv Z e' X z' w') {b : ℕ → ℝ}
    (hbu : Controlled (fun i => dressed ν (Unit.T ν) (M+1) (u i) 12 1) b)
    (hbv : Controlled (fun i => dressed ν (Unit.T ν) (M+1) (v i) 12 1) b)
    {t : ℝ} (ht : total b t ≠ 0) {s s' : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 t))
    (hs' : Tendsto s' atTop (𝓝 t)) :
    ∃ c : ℝ, Tendsto (fun i => tabled ν S p M (u i) (hu i) (s i) (z i) (w i)) atTop (𝓝 c) ∧
      Tendsto (fun i => tabled ν S p M (v i) (hv i) (s' i) (z' i) (w' i)) atTop (𝓝 c) := by
  let X₀ : Config 2 (0+0) := fun i => Fin.elim0 i
  let Z₀ : Config 2 0 := fun i => Fin.elim0 i
  let e₀ : Fin 0 → Fin 3 := fun i => Fin.elim0 i
  let z₀ : ℕ → Fin 0 → LatticeBond := fun _ i => Fin.elim0 i
  have hX : Function.Injective X := fun i j he => Fin.natAdd_injective (k+k) 1
    (hi (by rw [Fin.append_right,Fin.append_right,he]))
  have hZ : Function.Injective Z := Function.injective_of_subsingleton Z
  have hbX (i : Fin (k+k)) : ‖X i‖ < 1 := by
    have := hb (i.natAdd 1)
    rwa [Fin.append_right] at this
  have hbZ (i : Fin 1) : ‖Z i‖ < 1 := by
    have := hb (i.castAdd (k+k))
    rwa [Fin.append_left] at this
  -- the word with the bond, the bond alone and the word alone
  obtain ⟨a,ha₁,ha₂⟩ := m.controlled M hi hb h h'
  obtain ⟨a',ha₁',ha₂'⟩ := m.controlled M (Z := Z) (X := X₀) (e := e) (e' := e')
    (Fin.append_injective_iff.mpr ⟨hZ,fun {i} => Fin.elim0 (i : Fin 0),
      fun _ l => Fin.elim0 (l : Fin 0)⟩)
    (fun i => by
      induction i using Fin.addCases with
      | left i => rw [Fin.append_left]; exact hbZ i
      | right i => exact Fin.elim0 (i : Fin 0))
    ⟨h.bonds,tendsto_const_nhds (x := X₀)⟩ ⟨h'.bonds,tendsto_const_nhds (x := X₀)⟩
  have hA {a : ℕ → ℕ} {ha : ∀ i, 0 < a i} {y : ℕ → Config 2 (k+k)}
      (hy : Tendsto y atTop (𝓝 X)) : Approach a ha Z₀ e₀ X z₀ y :=
    ⟨⟨fun _ l => Fin.elim0 l,tendsto_pi_nhds.mpr fun l => Fin.elim0 l⟩,hy⟩
  obtain ⟨g,hg₁,hg₂⟩ := m.controlled M (Z := Z₀) (X := X) (e := e₀) (e' := e₀)
    (Fin.append_injective_iff.mpr ⟨fun {i} => Fin.elim0 (i : Fin 0),hX,
      fun i => Fin.elim0 (i : Fin 0)⟩)
    (fun i => by
      induction i using Fin.addCases with
      | left i => exact Fin.elim0 i
      | right i => rw [Fin.append_right]; exact hbX i)
    (hA h.sites) (hA h'.sites)
  refine ⟨total a t / total b t - total a' t / total b t * (total g t / total b t),?_,?_⟩
  · exact side hu ha₁ ha₁' hg₁ hbu ht hs
  exact side hv ha₂ ha₂' hg₂ hbv ht hs'
where
  side {a : ℕ → ℕ} (ha : ∀ i, 0 < a i) {y : ℕ → Fin 1 → LatticeBond}
      {x : ℕ → Config 2 (k+k)} {c c' g b : ℕ → ℝ} {t : ℝ} {s : ℕ → ℝ}
      (h₁ : Controlled (fun i => pinnedSeries ν (Unit.T ν) (M+1) (a i) 12 (y i)
        (Exterior.insertion ν S p (a i) (ha i) (x i))) c)
      (h₂ : Controlled (fun i => pinnedSeries ν (Unit.T ν) (M+1) (a i) 12 (y i)
        (Exterior.insertion ν S p (a i) (ha i) (fun i : Fin (0+0) => Fin.elim0 i))) c')
      (h₃ : Controlled (fun i => pinnedSeries ν (Unit.T ν) (M+1) (a i) 12
        (fun i : Fin 0 => Fin.elim0 i) (Exterior.insertion ν S p (a i) (ha i) (x i))) g)
      (h₄ : Controlled (fun i => dressed ν (Unit.T ν) (M+1) (a i) 12 1) b)
      (ht : total b t ≠ 0) (hs : Tendsto s atTop (𝓝 t)) :
      Tendsto (fun i => tabled ν S p M (a i) (ha i) (s i) (y i) (x i)) atTop
        (𝓝 (total c t / total b t - total c' t / total b t * (total g t / total b t))) := by
    obtain ⟨s₁,l₁⟩ := controlled_moving h₁ hs
    obtain ⟨s₂,l₂⟩ := controlled_moving h₂ hs
    obtain ⟨s₃,l₃⟩ := controlled_moving h₃ hs
    obtain ⟨s₄,l₄⟩ := controlled_moving h₄ hs
    refine ((l₁.div l₄ ht).sub ((l₂.div l₄ ht).mul (l₃.div l₄ ht))).congr' ?_
    filter_upwards [s₁,s₂,s₃,s₄,l₄.eventually_ne ht] with i i₁ i₂ i₃ i₄ i₅
    have hF := continuous_insertion ν S p (a i) (ha i) (x i)
    rw [insertion_one] at i₂
    rw [pinnedSeries_none (ha i) _ hF] at i₃
    have he := table_covariance (ha i) (y i) hF i₄ i₅ i₃ i₂ i₁
    simp only [Pi.div_apply]
    rw [insertion_one,pinnedSeries_none (ha i) _ hF]
    exact he.symm

/-- Doses at which the denominators of all support radii survive. -/
theorem Meshes.good (m : Meshes ν S hS p u hu v hv) :
    ∃ b : ℕ → ℕ → ℝ, Dense {t : ℝ | ∀ M, total (b M) t ≠ 0} ∧ ∀ M,
      Controlled (fun i => dressed ν (Unit.T ν) (M+1) (u i) 12 1) (b M) ∧
      Controlled (fun i => dressed ν (Unit.T ν) (M+1) (v i) 12 1) (b M) := by
  choose b hb using m.vacuum
  have hr (M : ℕ) := (hb M).1.regular (.of_forall fun _ => dressed_constant)
  refine ⟨b,?_,hb⟩
  have h := dense_iInter_of_isOpen (fun M => (hr M).1) (fun M => (hr M).2)
  exact h.mono fun t ht M => Set.mem_iInter.mp ht M

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion
end
