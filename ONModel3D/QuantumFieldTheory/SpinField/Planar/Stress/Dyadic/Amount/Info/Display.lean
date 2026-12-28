module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Mean
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Gibbs.Erase

/-!
# Restricting reports to a single neighborhood

The same global experiment supplies every local comparison. Entries
outside the neighborhood do not affect conditional updates. Their
recorded values may therefore be replaced by pure noise in the score.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block

open MeasureTheory ProbabilityTheory Critical NonGaussian Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Posterior

open QFTInfra.Foundation Height.Distance
open scoped Classical

variable {I : Type}

structure Display (N : Nets) (W : Grid.Window) (ν : Grid.Law)
    (r : ℕ) (ω : Nets.Sample) (b : Bool) (j : I → Nets.Label) (c : Site) (L n : ℕ)
    (bad : Finset Site) (A : Site → Finset I) (S : Profile → I × Fin 2 → Observable) : Prop where
  measurable : ∀ i, Measurable fun p : Profile × SpinConfiguration 2 => S p.1 i p.2
  local_row : ∀ x i, Local L (S x i)
  coverage : ∀ v ∈ interior n, v ∉ bad → Panel N r ω b j (A v) c L v
  retain : ∀ v ∈ interior n, v ∉ bad → ∀ x (u : I × Fin 2), u.1 ∈ A v →
    S x u = kept N W ν r ω b j (A v) x u
  omit_row : ∀ v ∈ interior n, v ∉ bad → ∀ x (u : I × Fin 2), u.1 ∉ A v →
    DependsOn (S x u) (ball c L v 3 : Set Site)ᶜ

variable {N : Nets} {W : Grid.Window} {ν : Grid.Law} {r : ℕ}
    {ω : Nets.Sample} {b : Bool} {j : I → Nets.Label} {c : Site} {L n : ℕ}
    {bad : Finset Site} {A : Site → Finset I} {S : Profile → I × Fin 2 → Observable}
    (d : Display N W ν r ω b j c L n bad A S)

include d in
theorem Display.fixed (x : Profile) (i : I × Fin 2) : Measurable (S x i) :=
  (d.measurable i).comp
    (show Measurable (fun σ : SpinConfiguration 2 => (x,σ)) from measurable_prodMk_left)

variable [Fintype I]

theorem Display.same {v : Site} (hv : v ∈ interior n) (hb : v ∉ bad)
    (x : Profile) (y : I × Fin 2 → ℝ) :
    Same c L (S x) (d.fixed x) y v (kept N W ν r ω b j (A v) x)
      (kept_measurable N W ν r ω b j (A v) x) y := by
  intro J _
  funext σ
  refine conditioned_erase _ _ _ _ _ _ _ _ fun u => ?_
  by_cases hu : u.1 ∈ A v
  · exact .inl ⟨d.retain v hv hb x u hu,rfl⟩
  right
  refine ⟨(d.omit_row v hv hb x u hu).mono ?_,?_⟩
  · exact Set.compl_subset_compl.mpr (Finset.coe_subset.mpr Finset.sdiff_subset)
  · rw [kept,ite_eq_right hu]
    exact fun _ _ _ => rfl

def Display.rate (x : Profile) (y : I × Fin 2 → ℝ) :
    Probe.Score (spins c L) (interior n) (conditional c L (S x) (d.fixed x) y) :=
  score c L (interior n) bad (S x) (d.fixed x) y
    (fun v => kept N W ν r ω b j (A v) x)
    (fun v => kept_measurable N W ν r ω b j (A v) x) (fun _ => y)
    (fun v hv hb => (d.coverage v hv hb).local_window W ν x)
    (fun _ hv hb => d.same hv hb x y)

theorem Display.rate_zero {v : Site} (hv : v ∉ interior n)
    (x : Profile) (y : I × Fin 2 → ℝ) (σ : SpinConfiguration 2) :
    (d.rate x y).score v σ = 0 := by
  simp only [rate,score,costAt,ite_eq_right hv]
  rfl

theorem Display.rate_eq {v : Site} (hv : v ∈ interior n) (hb : v ∉ bad)
    (w : Point 2) (p : Draw Height.Table I) :
    (d.rate (Height.level N.k N.D (w,p.2.1))
      (output (S (Height.level N.k N.D (w,p.2.1))) (p.1,p.2.2))).score v p.1 =
      localMark N W ν r ω b j (A v) c L v w p.2 p.1 := by
  simp only [rate,score,costAt,ite_eq_left hv,ite_eq_right hb,localMark,atHeight]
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
      costAt c L (interior n) bad (T p.2.1) (ht p.2.1) (fun _ => p.2.2) v p.1 := by
  refine measurable_costAt c L (interior n) bad
    (T := fun p : Draw Height.Table I => T p.2.1)
    (fun p => ht p.2.1) ?_
    (Z := fun p _ => p.2.2) (fun _ => measurable_snd.snd) measurable_fst v
  have hp : Measurable fun p : Draw Height.Table I × SpinConfiguration 2 =>
      (p.1.2.1,p.2) := measurable_fst.snd.fst.prodMk measurable_snd
  exact fun u i => (hm u i).comp hp

theorem Display.measurable_rate (w : Point 2) (v : Site) :
    Measurable fun p : Draw Height.Table I =>
      (d.rate (Height.level N.k N.D (w,p.2.1)) p.2.2).score v p.1 :=
  measurable_draw_cost (c := c) (L := L) (n := n) (bad := bad)
    (fun η u => atHeight N W ν r ω b j (A u) w η)
    (fun _ u => kept_measurable N W ν r ω b j (A u) _)
    (fun u => measurable_atHeight N W ν r ω b j (A u) w) v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block
end
