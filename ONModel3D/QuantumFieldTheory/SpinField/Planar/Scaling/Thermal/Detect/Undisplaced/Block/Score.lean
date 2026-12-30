module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Display
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Block.World
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Block.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Block.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Block.Conditional
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Gibbs.Erase

/-! Scores of a table of blocks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Block

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Block

section

variable {β : ℝ}

open MeasureTheory ProbabilityTheory Critical NonGaussian Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Posterior

variable (c : Site) (L : ℕ) (V₀ bad : Finset Site)
    {I K : Type} [Fintype I] [Fintype K]
    (S : I × Fin 2 → Observable) (hS : ∀ i, Measurable (S i)) (y : I × Fin 2 → ℝ)
    (T : Site → K × Fin 2 → Observable) (hT : ∀ v i, Measurable (T v i))
    (z : Site → K × Fin 2 → ℝ)

variable (β) in
def costAt (v : Site) : Observable :=
  if v ∈ V₀ then
    if v ∈ bad then fun _ => 1 else mark β c L (T v) (hT v) (z v) v
  else 0

theorem costAt_test (v : Site) : Gap.Report.Test (costAt β c L V₀ bad T hT z v) 1 := by
  unfold costAt
  split
  · split
    · exact ⟨measurable_const,fun _ => by norm_num⟩
    · exact mark_test ..
  · exact ⟨measurable_const,fun _ => by simp⟩

theorem costAt_range (v : Site) (σ : SpinConfiguration 2) :
    costAt β c L V₀ bad T hT z v σ ∈ Set.Icc (0 : ℝ) 1 := by
  unfold costAt
  split
  · split
    · exact ⟨zero_le_one,le_rfl⟩
    · exact mark_range ..
  · exact ⟨le_rfl,zero_le_one⟩

theorem costAt_support (hl : ∀ v ∈ V₀, v ∉ bad → ∀ i, Block.Local L (T v i)) (v : Site) :
    DependsOn (costAt β c L V₀ bad T hT z v) (ball c L v 4 : Set Site) := by
  unfold costAt
  by_cases hv : v ∈ V₀
  · rw [ite_eq_left hv]
    split
    · exact fun _ _ _ => rfl
    · exact mark_depends _ _ _ _ _ _ (hl v hv ‹_›)
  · rw [ite_eq_right hv]
    exact fun _ _ _ => rfl

def score (hl : ∀ v ∈ V₀, v ∉ bad → ∀ i, Block.Local L (T v i))
    (h : ∀ v ∈ V₀, v ∉ bad → Same β c L S hS y v (T v) (hT v) (z v)) :
    Probe.Score (spins c L) V₀ (conditional β c L S hS y) where
  score := costAt β c L V₀ bad T hT z
  managed := costAt_test c L V₀ bad T hT z
  positive v σ := (costAt_range c L V₀ bad T hT z v σ).1
  known v σ τ he := by
    refine costAt_support c L V₀ bad T hT z hl v ?_
    intro x hx
    have ht := (mem_move_box ..).mp (mem_ball.mp hx)
    exact he _ (by simpa using ht) x (index_mem c L x)
  probe := by
    intro v V σ τ hv hv' he g D hg hd
    rw [costAt,ite_eq_left hv]
    by_cases hb : v ∈ bad
    · rw [ite_eq_left hb]
      have hs (x) := abs_le.mp (hg.mean (conditional β c L S hS y V x).toMeasure)
      simp only [integral_const,probReal_univ,one_smul]
      linarith [(hs σ).2,(hs τ).1,(abs_nonneg _).trans (hg.2 τ)]
    · rw [ite_eq_right hb]
      exact (h v hv hb).probe hv' he hg hd

theorem measurable_costAt {U : Type} [MeasurableSpace U]
    {T : U → Site → K × Fin 2 → Observable} (hT : ∀ u v i, Measurable (T u v i))
    (hm : ∀ v i, Measurable fun p : U × SpinConfiguration 2 => T p.1 v i p.2)
    {Z : U → Site → K × Fin 2 → ℝ} (hZ : ∀ v, Measurable fun u => Z u v)
    {σ : U → SpinConfiguration 2} (hσ : Measurable σ) (v : Site) :
    Measurable fun u => costAt β c L V₀ bad (T u) (hT u) (Z u) v (σ u) := by
  unfold costAt
  by_cases hv : v ∈ V₀
  · by_cases hb : v ∈ bad
    · simp only [ite_eq_left hv,ite_eq_left hb]
      exact measurable_const
    · simp only [ite_eq_left hv,ite_eq_right hb]
      exact measurable_mark c L v (R := fun u => T u v) (fun u => hT u v)
        (hm v) (hZ v) hσ
  · simp only [ite_eq_right hv]
    exact measurable_const

end

section

variable {β : ℝ}

open MeasureTheory ProbabilityTheory Critical NonGaussian Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Posterior

open QFTInfra.Foundation Height.Distance
open scoped Classical

variable {I : Type}

variable {N : Nets} {W : Grid.Window} {ν : Grid.Law} {r : ℕ}
    {ω : Nets.Sample} {b : Bool} {j : I → Nets.Label} {c : Site} {L n : ℕ}
    {bad : Finset Site} {A : Site → Finset I} {S : Profile → I × Fin 2 → Observable}
    (d : Display N W ν r ω b j c L n bad A S)

variable [Fintype I]

theorem Display.same {v : Site} (hv : v ∈ interior n) (hb : v ∉ bad)
    (x : Profile) (y : I × Fin 2 → ℝ) :
    Same β c L (S x) (d.fixed x) y v (kept N W ν r ω b j (A v) x)
      (kept_measurable N W ν r ω b j (A v) x) y := by
  intro J _
  funext σ
  refine Posterior.conditioned_erase _ _ _ _ _ _ _ _ fun u => ?_
  by_cases hu : u.1 ∈ A v
  · exact .inl ⟨d.retain v hv hb x u hu,rfl⟩
  right
  refine ⟨(d.omit_row v hv hb x u hu).mono ?_,?_⟩
  · exact Set.compl_subset_compl.mpr (Finset.coe_subset.mpr Finset.sdiff_subset)
  · rw [kept,ite_eq_right hu]
    exact fun _ _ _ => rfl

def Display.rate (x : Profile) (y : I × Fin 2 → ℝ) :
    Probe.Score (spins c L) (interior n) (conditional β c L (S x) (d.fixed x) y) :=
  score c L (interior n) bad (S x) (d.fixed x) y
    (fun v => kept N W ν r ω b j (A v) x)
    (fun v => kept_measurable N W ν r ω b j (A v) x) (fun _ => y)
    (fun v hv hb => (d.coverage v hv hb).local_window W ν x)
    (fun _ hv hb => (Display.same d) hv hb x y)

theorem Display.rate_zero {v : Site} (hv : v ∉ interior n)
    (x : Profile) (y : I × Fin 2 → ℝ) (σ : SpinConfiguration 2) :
    ((Display.rate (β := β) d) x y).score v σ = 0 := by
  simp only [Display.rate,score,costAt,ite_eq_right hv]
  rfl

theorem Display.rate_eq {v : Site} (hv : v ∈ interior n) (hb : v ∉ bad)
    (w : Point 2) (p : Draw Height.Table I) :
    ((Display.rate (β := β) d) (Height.level N.k N.D (w,p.2.1))
      (output (S (Height.level N.k N.D (w,p.2.1))) (p.1,p.2.2))).score v p.1 =
      localMark β N W ν r ω b j (A v) c L v w p.2 p.1 := by
  simp only [Display.rate,score,costAt,ite_eq_left hv,ite_eq_right hb,localMark,atHeight]
  refine congrFun (mark_ignore _ _ _ _ _ _ _ ?_) _
  intro u
  by_cases hu : u.1 ∈ A v
  · exact .inl (congrArg (fun f : Observable => f p.1 + p.2.2 u) (d.retain v hv hb _ u hu))
  · right
    rw [kept,ite_eq_right hu]

private theorem measurable_draw_cost
    (T : Height.Table → Site → I × Fin 2 → Observable)
    (ht : ∀ η v i, Measurable (T η v i))
    (hm : ∀ v i, Measurable fun p : Height.Table × SpinConfiguration 2 => T p.1 v i p.2)
    (v : Site) :
    Measurable fun p : Draw Height.Table I =>
      costAt β c L (interior n) bad (T p.2.1) (ht p.2.1) (fun _ => p.2.2) v p.1 := by
  refine measurable_costAt c L (interior n) bad
    (T := fun p : Draw Height.Table I => T p.2.1)
    (fun p => ht p.2.1) ?_
    (Z := fun p _ => p.2.2) (fun _ => measurable_snd.snd) measurable_fst v
  have hp : Measurable fun p : Draw Height.Table I × SpinConfiguration 2 =>
      (p.1.2.1,p.2) := measurable_fst.snd.fst.prodMk measurable_snd
  exact fun u i => (hm u i).comp hp

theorem Display.measurable_rate (w : Point 2) (v : Site) :
    Measurable fun p : Draw Height.Table I =>
      ((Display.rate (β := β) d) (Height.level N.k N.D (w,p.2.1)) p.2.2).score v p.1 :=
  measurable_draw_cost (c := c) (L := L) (n := n) (bad := bad)
    (fun η u => atHeight N W ν r ω b j (A u) w η)
    (fun _ u => kept_measurable N W ν r ω b j (A u) _)
    (fun u => measurable_atHeight N W ν r ω b j (A u) w) v

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Block
end
